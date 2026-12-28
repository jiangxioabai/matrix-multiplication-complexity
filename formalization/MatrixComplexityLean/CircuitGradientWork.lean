import MatrixComplexityLean.CircuitGradientRank
import MatrixComplexityLean.VerificationInputNormalization
import MatrixComplexityLean.LocalPolynomialSimulation

/-!
# A linear work bound for the gradient of a scalar circuit

Two residual tests against the constants 0 and -1 recover the ordinary
gradient by subtraction. Input normalization accounts for repeated loads.
For bounded-degree polynomial outputs we also give a division-free version.
-/

noncomputable section

namespace MatrixComplexity.CircuitWork

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler
open MatrixProductVerification.ReverseChain Set ExactPolynomialAttention.JetCircuit

variable {I J : Type*} {s D : ℕ}

private theorem tape_eq {n : ℕ} (P : Source I n)
    (x : Data I) : P.toTape x = P.toProgram.differentialTape x := by
  induction P with
  | empty => rfl
  | push prev g ih =>
    simp only [Source.toTape, Source.toProgram, Program.differentialTape]
    rw [ih]
    cases g <;> rfl

theorem equality_gradient_work [Fintype I] [DecidableEq I] {n : ℕ}
    (P : Program I n) (tests : List (Fin n × Fin n)) {U : Set (Data I)}
    (hU : U.Nonempty) (h : ∀ x ∈ U, P.StandardRegularAt x) :
    EAC U (P.equalityGradient tests) (5*P.arithmeticCount + 3*tests.length) := by
  obtain ⟨b,hb⟩ := hU
  obtain ⟨p, rfl⟩ := exists_source_of_standardRegularAt P b (h b hb)
  obtain ⟨c,hc,_,hv,hr⟩ := p.exists_exactReverse tests
  refine ⟨c,hc,by simp,fun x hx => ⟨hr _ (h _ hx),?_⟩⟩
  rw [hv]
  exact funext fun i => by
    simpa only [Program.equalityGradient,tape_eq] using p.compileReverse_values tests x i

theorem eac_gradient_work [Fintype I] [Fintype J] [DecidableEq I]
    {F : Data I → ℝ} {G : Data I → Data J} {U : Set (Data I)} (hu : U.Nonempty)
    (H : EAC U (fun x (_ : Unit) => F x) s)
    (port : J → I) (hder : ∀ x ∈ U, ∀ j,
      HasDerivAt (fun t => F (axis x (port j) t)) (G x j) 0)
    (hopen : IsOpen U) :
    EAC U G (2*(5*s+3)+Fintype.card J) := by
  obtain ⟨c,hw,_,hv⟩ := H
  have h (a : ℝ) :
      EAC U (fun x j => (F x - a) * G x j) (5*s+3) := by
    let d := c.constantWire a
    let tests := [(d.port (some ()),d.port none)]
    have reg (x : Data I) (hx : x ∈ U) : d.program.StandardRegularAt x := by
      change (c.constantWire a).RegularAt x
      rw [Code.regularAt_constantWire]
      exact (hv _ hx).1
    have hpot (x : Data I) (hx : x ∈ U) : d.program.equalityPotential tests x = (F x - a) ^ 2 / 2 := by
      change ((d.value x (some ()) - d.value x none)^2 + 0) / 2 = _
      simp only [d,Code.value_constantWire_old,Code.value_constantWire_new,(hv x hx).2,add_zero]
    refine (((equality_gradient_work d.program tests hu reg).view port).mono
      (Nat.add_le_add (Nat.mul_le_mul_left 5 hw) (Nat.le_refl 3))).congrOn ?_
    intro x hx j
    have he := d.program.hasDerivAt_equalityPotential tests x (Pi.single (port j) 1) (reg _ hx)
    have hs : dot (d.program.equalityGradient tests x) (Pi.single (port j) 1) =
        d.program.equalityGradient tests x (port j) := by
      rw [dot,Fintype.sum_eq_single (port j)]
      · simp
      · intro t ht; simp [Pi.single_eq_of_ne ht]
    rw [hs] at he
    have hz : axis x (port j) 0 = x := by funext; simp [axis]
    have ht : Continuous (axis x (port j)) := by unfold axis; fun_prop
    have heq : (fun t => (F (axis x (port j) t) - a)^2 / 2) =ᶠ[nhds (0:ℝ)]
        fun t => d.program.equalityPotential tests (axis x (port j) t) := by
      filter_upwards [ht.continuousAt (x := 0) (hopen.mem_nhds (hz.symm ▸ hx : axis x (port j) 0 ∈ U))]
        with t ht'
      exact (hpot _ ht').symm
    have h' := (((hder x hx j).sub_const a).pow 2).div_const 2
    have he' := (he.congr_of_eventuallyEq heq).unique h'
    rw [hz] at he'
    rw [he']
    ring
  have H' := ((h (-1)).pair (h 0)).thenDo
    ((df_op .sub (@Sum.inl J J) Sum.inr).asEAC univ)
  rw [two_mul]
  apply H'.congr
  intro x j
  change (F x - -1)*G x j - (F x - 0)*G x j = _
  ring

def gradCost (D n m s : ℕ) := n + jetCost D * (2*(5*s+3)+m) + m*(D+1)

theorem df_polynomial_gradient [Fintype I] [Fintype J] [DecidableEq I]
    {F : Data I → ℝ} {G : Data I → Data J} (H : DF (fun x (_ : Unit) => F x) s)
    (port : J → I) (hder : ∀ x j, HasDerivAt (fun t => F (axis x (port j) t)) (G x j) 0)
    (hdeg : ∀ j, LineDegree (fun x => G x j) D) :
    DF G (gradCost D (Fintype.card I) (Fintype.card J) s) :=
  local_polynomial_simulation 0 Filter.univ_mem
    (eac_gradient_work univ_nonempty (H.asEAC univ) port (fun x _ => hder x) isOpen_univ) hdeg

end MatrixComplexity.CircuitWork
