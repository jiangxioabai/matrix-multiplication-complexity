import MatrixComplexityLean.MemoryModel
import MatrixComplexityLean.MemoryJointCharge
import MatrixComplexityLean.MemoryRecomputationMixedCircuit
import MatrixComplexityLean.ClippingInputDependence

/-! # Slot responses and an arity bound with a discount for unary operations -/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention

open CircuitWork ArithmeticInputCode MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler
open Set

variable {n d q : ℕ}

open PerExampleGradientClipping MatrixProductVerification.ReverseChain
open LinearMap Module

theorem arity_charge {I : Type} [DecidableEq I] {s : ℕ} (P : Program I s) :
    transCount P + (clippingConsumedInputs P).card ≤ 2 * P.arithmeticCount := by
  induction P with
  | empty => exact le_rfl
  | push P gate ih =>
    have hone (a : Fin _) : (clippingDirectInput P a).toFinset.card ≤ 1 := by
      rw [Option.card_toFinset]
      cases clippingDirectInput P a <;> simp
    have hpair (a b : Fin _) :
        ((clippingDirectInput P a).toFinset ∪ (clippingDirectInput P b).toFinset).card ≤ 2 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add (hone a) (hone b))
    rw [clippingConsumedInputs]
    refine (Nat.add_le_add_left (Finset.card_union_le _ _) _).trans ?_
    cases gate with
    | input _ | constant _ =>
      change (transCount P + 0) + ((clippingConsumedInputs P).card + 0) ≤ 2 * (P.arithmeticCount + 0)
      omega
    | add a b | sub a b | binary _ a b =>
      change (transCount P + 0) + ((clippingConsumedInputs P).card +
        ((clippingDirectInput P a).toFinset ∪ (clippingDirectInput P b).toFinset).card) ≤
        2 * (P.arithmeticCount + 1)
      have := hpair a b
      omega
    | unary _ a =>
      change (transCount P + 1) + ((clippingConsumedInputs P).card +
        (clippingDirectInput P a).toFinset.card) ≤ 2 * (P.arithmeticCount + 1)
      have := hone a
      omega

variable (P : Protocol n d q)

def response (x : Data (Arg n d)) (u : Fin P.load.length) :
    Data (Fin q) →ₗ[ℝ] ℝ := scorePairing (programSlotPartial P.load.program (P.graph x) u)

theorem response_deriv (x : Data (Arg n d)) (u : Fin P.load.length) (y : Data (Fin q)) :
    response P x u y = deriv (fun t => P.load.program.eval
      (fun a => P.graph x a + t * Sum.elim (0 : Data (Arg n d)) y a) u) 0 :=
  (program_derivative_in_slots _ _ _ (P.load.program.hasDerivativeDataAt_of_standardRegularAt
    _ (P.regular x)) y).symm

theorem response_tangent (x : Data (Arg n d)) (u : Fin P.load.length) (y : Data (Fin q)) :
    response P x u y = (P.load.program.differentialTape (P.graph x)).tangents
      (Sum.elim (0 : Data (Arg n d)) y) u := by
  rw [response_deriv]
  exact (P.load.program.hasDerivAt_eval_differentialTape _ _
    (P.load.program.hasDerivativeDataAt_of_standardRegularAt _ (P.regular x)) u).deriv

def recover : Data (Fin q) →ₗ[ℝ] Data (Output n) :=
  LinearMap.pi fun o => (↑(n+1) : ℝ) •
    (response P (test d o.1) (P.load.port o.2.succ) -
      response P (test d o.1) (P.load.port 0))

theorem port_not_slot (j : Row n) (k : Fin q) :
    clippingDirectInput P.load.program (P.load.port j) ≠ some (.inr k) := by
  intro h
  have he (x : Data (Arg n d)) : back x j = P.save.value (raw x) k :=
    (congrFun (P.correct x) j).symm.trans
      (eval_of_clippingDirectInput _ _ h (P.graph x))
  have hh : back (test d j) j = back (0 : Data (Arg n d)) j :=
    (he (test d j)).trans (he 0).symm
  rw [back_test,back_zero] at hh
  exact (by positivity : (0 : ℝ) < 1 / (↑(n+1) : ℝ)).ne hh.symm

theorem recover_rank : P.trans + finrank ℝ (LinearMap.range (recover P)) ≤ 2 * P.work := by
  let S := clippingConsumedInputs P.load.program
  let a : Data (Fin q) →ₗ[ℝ] Data (↥S) := LinearMap.pi fun i =>
    match i.val with
    | .inl _ => 0
    | .inr k => LinearMap.proj k
  have hz (y : Data (Fin q)) (hy : a y = 0) (x : Data (Arg n d)) (j : Row n) :
      response P x (P.load.port j) y = 0 := by
    rw [response_deriv]
    have hh : (fun t : ℝ => P.load.program.eval
        (fun u => P.graph x u + t * Sum.elim (0 : Data (Arg n d)) y u) (P.load.port j)) =
        (fun _ => P.load.program.eval (P.graph x) (P.load.port j)) := by
      funext t
      apply eval_eq_of_agree_clippingInputDependencies
      rintro (u|k) hu
      · simp
      · have hk : Sum.inr k ∈ S := (Finset.mem_union.mp hu).resolve_right (by
          intro h
          exact port_not_slot P j k (by simpa using h))
        have he : y k = 0 := congrFun hy ⟨.inr k,hk⟩
        simp [he]
    rw [hh]
    exact (hasDerivAt_const _ _).deriv
  obtain ⟨B,hB⟩ := factor_of_zero a (recover P) (by
    intro y hy
    funext o
    change (↑(n+1) : ℝ) * (response P _ _ y - response P _ _ y) = 0
    rw [hz y hy,hz y hy,sub_self,mul_zero])
  have hr : LinearMap.range (recover P) ≤ LinearMap.range B := by
    rintro _ ⟨y,rfl⟩
    exact ⟨_,hB y⟩
  have h := (Submodule.finrank_mono hr).trans B.finrank_range_le
  simp only [Data,finrank_fintype_fun_eq_card,Fintype.card_coe] at h
  exact (Nat.add_le_add_left h P.trans).trans (arity_charge _)

end MatrixComplexity.MemoryRecomputationAttention
