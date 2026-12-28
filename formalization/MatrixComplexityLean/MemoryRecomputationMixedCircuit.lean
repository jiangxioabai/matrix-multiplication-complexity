import MatrixComplexityLean.ArithmeticLocalMixed
import MatrixComplexityLean.CoefficientRankIndex
import MatrixComplexityLean.MemoryRecomputationProjection
import MatrixComplexityLean.VerificationBorderLimit
import MatrixComplexityLean.VerificationReverseGradient

/-!
# Mixed derivatives of a backward circuit with stored scalars

A stored scalar may carry an arbitrary mixed input derivative. The first
derivative of the backward program propagates this term, and the remaining
mixed coefficient uses only the backward program's common rank terms.
-/

namespace MatrixComplexity.MemoryRecomputationAttention

open BilinearAlgorithms DeltaRule
open MatrixProductVerification MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseChain
open Filter
open scoped BigOperators Topology

noncomputable section

variable {X I J H : Type*}

private def evalWithInputMixed {n : ℕ} (P : Program X n) (base : X → ℝ)
    (left : X → I → ℝ) (right : X → J → ℝ) (mixed : X → I → J → ℝ) : Fin n → Jet I J :=
  P.runWith Jet.constant (fun x => ⟨base x, left x, right x, mixed x⟩)
    Jet.add Jet.sub Jet.unary Jet.binary

private def addMixedResponse (ordinary : Jet I J) (response : Jet (I × J) Unit) : Jet I J :=
  ⟨ordinary.value, ordinary.left, ordinary.right,
    fun i j => ordinary.mixed i j + response.left (i, j)⟩

private theorem addMixedResponse_add (a b : Jet I J) (da db : Jet (I × J) Unit) :
    Jet.add (addMixedResponse a da) (addMixedResponse b db) =
      addMixedResponse (Jet.add a b) (Jet.add da db) := by
  unfold addMixedResponse Jet.add
  congr 1
  funext i j
  simp only [Pi.add_apply]
  ring

private theorem addMixedResponse_sub (a b : Jet I J) (da db : Jet (I × J) Unit) :
    Jet.sub (addMixedResponse a da) (addMixedResponse b db) =
      addMixedResponse (Jet.sub a b) (Jet.sub da db) := by
  unfold addMixedResponse Jet.sub
  congr 1
  funext i j
  simp only [Pi.sub_apply]
  ring

private theorem addMixedResponse_unary (op : Unary) (a : Jet I J) (da : Jet (I × J) Unit)
    (h : da.value = a.value) : Jet.unary op (addMixedResponse a da) =
      addMixedResponse (Jet.unary op a) (Jet.unary op da) := by
  simp only [addMixedResponse,Jet.unary]
  congr 1
  funext i j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h, product]
  ring

private theorem addMixedResponse_binary (op : Binary) (a b : Jet I J) (da db : Jet (I × J) Unit)
    (ha : da.value = a.value) (hb : db.value = b.value) :
    Jet.binary op (addMixedResponse a da) (addMixedResponse b db) =
      addMixedResponse (Jet.binary op a b) (Jet.binary op da db) := by
  simp only [addMixedResponse,Jet.binary]
  congr 1
  funext i j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha, hb, product, Jet.binaryRowLeft, Jet.binaryRowRight]
  ring

private theorem evalWithInputMixed_split {n : ℕ} (P : Program X n) (base : X → ℝ)
    (left : X → I → ℝ) (right : X → J → ℝ) (mixed : X → I → J → ℝ) (g : Fin n) :
    evalWithInputMixed P base left right mixed g = addMixedResponse (P.evalJet base left right g)
      (P.evalJet base (fun x (p : I × J) => mixed x p.1 p.2) (fun _ (_ : Unit) => 0) g) := by
  let directions (x : X) (p : I × J) := mixed x p.1 p.2
  let zeroRight (_ : X) (_ : Unit) : ℝ := 0
  induction P with
  | empty => exact Fin.elim0 g
  | push prev gate ih =>
    let m := evalWithInputMixed prev base left right mixed
    let f := prev.evalJet base left right
    let u := prev.evalJet base directions zeroRight
    have hv (a : Fin _) : (u a).value = (f a).value :=
      (prev.evalJet_value_eq_eval base directions zeroRight a).trans
        (prev.evalJet_value_eq_eval base left right a).symm
    refine Fin.cases ?_ ih g
    cases gate with
    | constant a =>
      change Jet.constant a = addMixedResponse (Jet.constant a) (Jet.constant a)
      simp [Jet.constant, addMixedResponse]; rfl
    | input x =>
      change Jet.mk (base x) (left x) (right x) (mixed x) =
        addMixedResponse (Jet.input (base x) (left x) (right x))
          (Jet.input (base x) (directions x) (zeroRight x))
      simp [Jet.input, addMixedResponse, directions]
    | add a b =>
      change Jet.add (m a) (m b) = addMixedResponse (Jet.add (f a) (f b)) (Jet.add (u a) (u b))
      change ∀ a, m a = addMixedResponse (f a) (u a) at ih
      rw [ih a, ih b]
      exact addMixedResponse_add _ _ _ _
    | sub a b =>
      change Jet.sub (m a) (m b) = addMixedResponse (Jet.sub (f a) (f b)) (Jet.sub (u a) (u b))
      change ∀ a, m a = addMixedResponse (f a) (u a) at ih
      rw [ih a, ih b]
      exact addMixedResponse_sub _ _ _ _
    | unary op a =>
      change Jet.unary op (m a) = addMixedResponse (Jet.unary op (f a)) (Jet.unary op (u a))
      change ∀ a, m a = addMixedResponse (f a) (u a) at ih
      rw [ih a]
      exact addMixedResponse_unary _ _ _ (hv a)
    | binary op a b =>
      change Jet.binary op (m a) (m b) = addMixedResponse (Jet.binary op (f a) (f b))
        (Jet.binary op (u a) (u b))
      change ∀ a, m a = addMixedResponse (f a) (u a) at ih
      rw [ih a, ih b]
      exact addMixedResponse_binary _ _ _ _ _ (hv a) (hv b)

private theorem evalWithInputMixed_realizes {n : ℕ} (P : Program X n)
    (base : X → ℝ) (left : X → I → ℝ) (right : X → J → ℝ) (mixed : X → I → J → ℝ)
    (i : I) (j : J) (curve : ℝ → ℝ → X → ℝ)
    (hcurve : ∀ x, SliceJet (fun s t => curve s t x) (base x) (left x i) (right x j) (mixed x i j))
    (hreg : P.HasDerivativeDataAt base) (g : Fin n) :
    let a := evalWithInputMixed P base left right mixed g
    SliceJet (fun s t => P.eval (curve s t) g) a.value (a.left i) (a.right j) (a.mixed i j) := by
  induction P with
  | empty => exact Fin.elim0 g
  | push prev gate ih =>
    have hprev := ih hreg.1
    have heval (u : Fin _) : (evalWithInputMixed prev base left right mixed u).value = prev.eval base u := by
      rw [evalWithInputMixed_split]
      exact prev.evalJet_value_eq_eval base left right u
    refine Fin.cases ?_ hprev g
    cases gate with
    | constant a => exact SliceJet.constant a
    | input x => exact hcurve x
    | add a b => exact SliceJet.add (hprev a) (hprev b)
    | sub a b => exact SliceJet.sub (hprev a) (hprev b)
    | unary op a =>
      have hop : op.DerivativeDataAt (prev.eval base a) := hreg.2
      rw [← heval a] at hop
      exact SliceJet.unary op i j (hprev a) hop
    | binary op a b =>
      have hop : op.DerivativeDataAt (prev.eval base a) (prev.eval base b) := hreg.2
      rw [← heval a, ← heval b] at hop
      exact SliceJet.binary op i j (hprev a) (hprev b) hop

/-- The first part is the mixed derivative of the backward operation with
the same first-order directions and no mixed change in its inputs. -/
theorem program_mixed_eq_residual_add_input_derivative {n : ℕ} (P : Program X n)
    (base : X → ℝ) (left : X → I → ℝ) (right : X → J → ℝ) (mixed : X → I → J → ℝ)
    (i : I) (j : J) (curve : ℝ → ℝ → X → ℝ)
    (hcurve : ∀ x, SliceJet (fun s t => curve s t x) (base x) (left x i) (right x j) (mixed x i j))
    (hreg : P.HasDerivativeDataAt base) (g : Fin n) :
    deriv (leftSlope fun s t => P.eval (curve s t) g) 0 =
      (P.evalJet base left right g).mixed i j +
        deriv (fun u => P.eval (fun x => base x + u * mixed x i j) g) 0 := by
  have h := (evalWithInputMixed_realizes P base left right mixed i j curve hcurve hreg g).mixed.deriv
  rw [evalWithInputMixed_split] at h
  have hResponse := (P.evalJet_realizes base (fun x (p : I × J) => mixed x p.1 p.2)
      (fun _ (_ : Unit) => 0) (i, j) () hreg g).left.deriv
  have hDirection : deriv (fun u => P.eval (fun x => base x + u * mixed x i j) g) 0 =
      (P.evalJet base (fun x (p : I × J) => mixed x p.1 p.2) (fun _ (_ : Unit) => 0) g).left (i, j) := by
    simpa only [mul_zero, add_zero] using hResponse
  simpa only [addMixedResponse, ← hDirection] using h

private def registerSeed {n : ℕ} (g : Fin n) (a : Fin n) : ℝ := if a = g then 1 else 0

/-- The partial derivative on one independent stored slot at the chosen base. -/
def programSlotPartial [DecidableEq X] {q n : ℕ} (P : Program (X ⊕ Fin q) n)
    (base : X ⊕ Fin q → ℝ) (g : Fin n) (k : Fin q) : ℝ :=
  ((P.differentialTape base).reverse (registerSeed g)) (.inr k)

theorem program_derivative_in_slots [Fintype X] [DecidableEq X] {q n : ℕ}
    (P : Program (X ⊕ Fin q) n) (base : X ⊕ Fin q → ℝ) (g : Fin n)
    (hreg : P.HasDerivativeDataAt base) (direction : Fin q → ℝ) :
    deriv (fun u => P.eval (fun x => base x + u * Sum.elim (0 : X → ℝ) direction x) g) 0 =
      ∑ k, programSlotPartial P base g k * direction k := by
  let tape := P.differentialTape base
  let d : X ⊕ Fin q → ℝ := Sum.elim 0 direction
  have h := (P.hasDerivAt_eval_differentialTape base d hreg g).deriv
  change deriv (fun u => P.eval (fun x => base x + u * d x) g) 0 = _
  rw [h]
  have hSeed : dot (registerSeed g) (tape.tangents d) = tape.tangents d g := by
    simp only [dot, registerSeed, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change tape.tangents d g = _
  rw [← hSeed, ← tape.dot_reverse (registerSeed g) d]
  simp only [dot, Fintype.sum_sum_type, d, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add, tape, programSlotPartial]

theorem programSlotPartial_eq_deriv [Fintype X] [DecidableEq X] {q n : ℕ}
    (P : Program (X ⊕ Fin q) n) (base : X ⊕ Fin q → ℝ) (g : Fin n)
    (hreg : P.HasDerivativeDataAt base) (k : Fin q) :
    deriv (fun u => P.eval (fun x => base x + u * Sum.elim (0 : X → ℝ) (fun j : Fin q => if j = k then 1 else 0) x) g) 0 =
      programSlotPartial P base g k := by
  rw [program_derivative_in_slots P base g hreg]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The mixed input derivatives vanish off the stored slots. Their actual
values on those slots are arbitrary functions of the two directions. -/
theorem backwardProgram_mixed_eq_residual_add_slots [Fintype X] [DecidableEq X] {q n : ℕ}
    (P : Program (X ⊕ Fin q) n) (base : X ⊕ Fin q → ℝ)
    (left : (X ⊕ Fin q) → I → ℝ) (right : (X ⊕ Fin q) → J → ℝ)
    (storedMixed : I → J → Fin q → ℝ) (i : I) (j : J) (curve : ℝ → ℝ → (X ⊕ Fin q) → ℝ)
    (hcurve : ∀ x, SliceJet (fun s t => curve s t x) (base x) (left x i) (right x j)
      (Sum.elim 0 (storedMixed i j) x)) (hreg : P.StandardRegularAt base) (g : Fin n) :
    deriv (leftSlope fun s t => P.eval (curve s t) g) 0 =
      (P.evalJet base left right g).mixed i j + ∑ k, programSlotPartial P base g k * storedMixed i j k := by
  have h := P.hasDerivativeDataAt_of_standardRegularAt base hreg
  rw [program_mixed_eq_residual_add_input_derivative P base left right
    (fun x i j => Sum.elim 0 (storedMixed i j) x) i j curve hcurve h g]
  rw [program_derivative_in_slots P base g h]

theorem backwardProgram_residual_decomposition {n : ℕ} (P : Program X n) (base : X → ℝ)
    (left : X → I → ℝ) (right : X → J → ℝ) (ports : H → Fin n) :
    Nonempty (CoefficientDecomposition (fun i j h => (P.evalJet base left right (ports h)).mixed i j)
      (Fin (2 * P.nonlinearCount))) := by
  obtain ⟨_, terms, a, b, c, hcard, hcoeff⟩ :=
    coefficientRankAtMost_mixedJet_twice_nonlinearCount P base left right ports
  obtain ⟨A, B, C, heq⟩ := exists_fin_rank_terms_of_card_le terms hcard a b c
  exact ⟨⟨A, B, C, fun i j h => (hcoeff (i, j, h)).trans (heq i j h)⟩⟩

/-- The linear map sending a vector of row coefficients to its weighted sum. -/
def combineRows {A B : Type*} [Fintype A] (rows : A → B → ℝ) : (A → ℝ) →ₗ[ℝ] (B → ℝ) where
  toFun c b := ∑ a, c a * rows a b
  map_add' c d := by
    funext b
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' k c := by
    funext b
    change (∑ a, (k * c a) * rows a b) = k * ∑ a, c a * rows a b
    rw [Finset.mul_sum]
    simp only [mul_assoc]

private theorem sum_combinedRows_mul {A B : Type*} [Fintype A] [Fintype B]
    (rows : A → B → ℝ) (c : A → ℝ) (f : B → ℝ) :
    (∑ b, combineRows rows c b * f b) = ∑ a, c a * (∑ b, rows a b * f b) := by
  change (∑ b, (∑ a, c a * rows a b) * f b) = _
  calc
    _ = ∑ b, ∑ a, (c a * rows a b) * f b := by simp only [Finset.sum_mul]
    _ = ∑ a, ∑ b, (c a * rows a b) * f b := Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum, mul_assoc]

def scoreRelationSlotRows [DecidableEq X] [Fintype H] {q n ℓ : ℕ}
    (P : Program (X ⊕ Fin q) n) (base : X ⊕ Fin q → ℝ) (ports : H → Fin n)
    (relation : Fin ℓ → H → ℝ) (a : Fin ℓ) (k : Fin q) : ℝ :=
  ∑ h, relation a h * programSlotPartial P base (ports h) k

private theorem mixedDerivative_weighted_sum [Fintype H] (f : H → ℝ → ℝ → ℝ)
    (weight : H → ℝ) (jet : H → Jet I J) (i : I) (j : J)
    (hJet : ∀ h, SliceJet (f h) (jet h).value ((jet h).left i) ((jet h).right j) ((jet h).mixed i j)) :
    deriv (leftSlope fun s t => ∑ h, weight h * f h s t) 0 = ∑ h, weight h * (jet h).mixed i j := by
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ h : H, DifferentiableAt ℝ (fun s => f h s t) 0 :=
    eventually_all.mpr (fun h => (hJet h).nearbyLeft)
  have hLeft : (leftSlope fun s t => ∑ h, weight h * f h s t) =ᶠ[𝓝 (0 : ℝ)]
      fun t => ∑ h, weight h * leftSlope (f h) t := by
    filter_upwards [hNear] with t ht
    exact (HasDerivAt.fun_sum (u := Finset.univ) (fun h _ => (ht h).hasDerivAt.const_mul (weight h))).deriv
  have hMixed : HasDerivAt (fun t => ∑ h, weight h * leftSlope (f h) t)
      (∑ h, weight h * (jet h).mixed i j) 0 :=
    HasDerivAt.fun_sum (fun h _ => (hJet h).mixed.const_mul (weight h))
  exact (hMixed.congr_of_eventuallyEq hLeft).deriv

/-- Mixed score relations along actual backward program curves yield the
projection of Section 3.3 once the joint dimension charge is supplied. -/
theorem exists_projection_of_backwardProgram_relation {O : Type*} [Fintype O] [Fintype H]
    [Fintype X] [DecidableEq X] {q n ℓ : ℕ} (T : I → J → O → ℝ)
    (P : Program (X ⊕ Fin q) n) (base : X ⊕ Fin q → ℝ) (ports : H → Fin n)
    (left : (X ⊕ Fin q) → I → ℝ) (right : (X ⊕ Fin q) → J → ℝ)
    (storedMixed : I → J → Fin q → ℝ) (curve : I → J → ℝ → ℝ → (X ⊕ Fin q) → ℝ)
    (hCurve : ∀ i j x, SliceJet (fun s t => curve i j s t x) (base x) (left x i) (right x j)
      (Sum.elim 0 (storedMixed i j) x)) (hReg : P.StandardRegularAt base)
    (scoreRows : Fin ℓ → O → ℝ) (relation : Fin ℓ → H → ℝ)
    (hIndependent : Function.Injective (combineRows scoreRows))
    (offset : I → J → Fin ℓ → ℝ → ℝ) (slope : I → J → Fin ℓ → ℝ)
    (hRelation : ∀ i j a,
      (fun p : ℝ × ℝ => ∑ h, relation a h * P.eval (curve i j p.1 p.2) (ports h))
        =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))]
        (fun p => offset i j a p.2 + p.1 * (slope i j a + p.2 * (∑ o, scoreRows a o * T i j o))))
    (hJointCharge : Fintype.card O - ℓ + Module.finrank ℝ (LinearMap.range
      (combineRows (scoreRelationSlotRows P base ports relation))) ≤ q) :
    ∃ W : Submodule ℝ (O → ℝ), Fintype.card O - q ≤ Module.finrank ℝ W ∧
      Nonempty (CoefficientDecomposition (projectedCoefficients T W) (Fin (2 * P.nonlinearCount))) := by
  let slotRows := scoreRelationSlotRows P base ports relation
  let residual (i : I) (j : J) (a : Fin ℓ) := ∑ h, relation a h * (P.evalJet base left right (ports h)).mixed i j
  have hRank := coefficientRankAtMost_outputLinear
    (coefficientRankAtMost_mixedJet_twice_nonlinearCount P base left right ports)
    (combineRows (fun h a => relation a h))
  obtain ⟨_, terms, u, v, w, hCard, hTensor⟩ := hRank
  obtain ⟨U, V, W, hPad⟩ := exists_fin_rank_terms_of_card_le terms hCard u v w
  let decomposition : CoefficientDecomposition residual (Fin (2 * P.nonlinearCount)) :=
    ⟨U, V, W, fun i j a => by
      have ht := (hTensor (i, j, a)).trans (hPad i j a)
      simpa only [combineRows,LinearMap.coe_mk,AddHom.coe_mk,residual,mul_comm] using ht⟩
  have hRows (i : I) (j : J) (a : Fin ℓ) :
      (∑ o, scoreRows a o * T i j o) = residual i j a + ∑ k, slotRows a k * storedMixed i j k := by
    let f (h : H) (s t : ℝ) := P.eval (curve i j s t) (ports h)
    let mixed (x : X ⊕ Fin q) (i : I) (j : J) := Sum.elim (0 : X → ℝ) (storedMixed i j) x
    let jet (h : H) := evalWithInputMixed P base left right mixed (ports h)
    have hJet (h : H) : SliceJet (f h) (jet h).value ((jet h).left i) ((jet h).right j) ((jet h).mixed i j) :=
      evalWithInputMixed_realizes P base left right mixed i j (curve i j) (hCurve i j)
        (P.hasDerivativeDataAt_of_standardRegularAt base hReg) (ports h)
    have hPart (h : H) : (jet h).mixed i j = (P.evalJet base left right (ports h)).mixed i j +
        ∑ k, programSlotPartial P base (ports h) k * storedMixed i j k :=
      (hJet h).mixed.deriv.symm.trans
        (backwardProgram_mixed_eq_residual_add_slots P base left right storedMixed i j (curve i j)
          (hCurve i j) hReg (ports h))
    have hTarget := mixedDerivative_eq_coefficient_of_local_formula
      (fun s t => ∑ h, relation a h * f h s t) (offset i j a) (slope i j a)
      (∑ o, scoreRows a o * T i j o) (hRelation i j a)
    calc
      _ = ∑ h, relation a h * (jet h).mixed i j :=
        hTarget.symm.trans (mixedDerivative_weighted_sum f (relation a) jet i j hJet)
      _ = residual i j a + ∑ h, ∑ k, relation a h *
          (programSlotPartial P base (ports h) k * storedMixed i j k) := by
        simp only [hPart, mul_add, Finset.sum_add_distrib, Finset.mul_sum, residual]
      _ = residual i j a + ∑ k, ∑ h, relation a h *
          (programSlotPartial P base (ports h) k * storedMixed i j k) := by
        congr 1
        exact Finset.sum_comm
      _ = _ := by simp only [slotRows, scoreRelationSlotRows, Finset.sum_mul, mul_assoc]
  refine exists_projection_after_storage_elimination T (combineRows scoreRows) (combineRows slotRows)
    storedMixed decomposition hIndependent ?_ hJointCharge
  intro i j c
  rw [sum_combinedRows_mul scoreRows c (T i j), sum_combinedRows_mul slotRows c (storedMixed i j)]
  simp only [hRows, mul_add, Finset.sum_add_distrib]

private theorem scoreUnit_mul_unit {N d m : ℕ} (i : Fin N × Fin d) (j : Fin d × Fin m)
    (o : Fin N × Fin m) :
    (Matrix.single i.1 i.2 (1 : ℝ) * Matrix.single j.1 j.2 (1 : ℝ)) o.1 o.2 =
      rectangularCoefficients i j o := by
  rcases i with ⟨i, k⟩
  rcases j with ⟨l, j⟩
  by_cases h : k = l
  · subst l
    rw [Matrix.single_mul_single_same]
    simp [rectangularCoefficients, Matrix.single_apply, and_comm, and_left_comm]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ h (1:ℝ)]
    simp [rectangularCoefficients, h]

/-- On matrix-unit slices, the weighted score relation is affine in the
left parameter and its mixed coefficient is the projected product tensor. -/
theorem weighted_score_productSlice {N d m : ℕ}
    (Q : Matrix (Fin N) (Fin d) ℝ) (K : Matrix (Fin d) (Fin m) ℝ)
    (i : Fin N × Fin d) (j : Fin d × Fin m) (weight : Fin N × Fin m → ℝ) (constant s t : ℝ) :
    let U := Matrix.single i.1 i.2 (1 : ℝ)
    let V := Matrix.single j.1 j.2 (1 : ℝ)
    constant + (∑ o, weight o * ((Q + s • U) * (K + t • V)) o.1 o.2) =
      (constant + ∑ o, weight o * (Q * (K + t • V)) o.1 o.2) +
        s * ((∑ o, weight o * (U * K) o.1 o.2) + t * ∑ o, weight o * rectangularCoefficients i j o) := by
  let U := Matrix.single i.1 i.2 (1 : ℝ)
  let V := Matrix.single j.1 j.2 (1 : ℝ)
  let measure : Matrix (Fin N) (Fin m) ℝ →ₗ[ℝ] ℝ := {
    toFun := fun M => ∑ o, weight o * M o.1 o.2
    map_add' := by
      intro A B
      simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro a M
      change (∑ o, weight o * ((a • M) o.1 o.2)) = a * ∑ o, weight o * M o.1 o.2
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring }
  have hCoefficient : measure (U * V) = ∑ o, weight o * rectangularCoefficients i j o := by
    change (∑ o, weight o * (U * V) o.1 o.2) = _
    exact Finset.sum_congr rfl (fun o _ => congrArg (fun z => weight o * z) (scoreUnit_mul_unit i j o))
  change constant + measure ((Q + s • U) * (K + t • V)) =
    (constant + measure (Q * (K + t • V))) + s * (measure (U * K) + t * ∑ o, weight o * rectangularCoefficients i j o)
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add U, Matrix.mul_smul U,
    map_add, map_smul, hCoefficient, smul_eq_mul, add_assoc]

theorem program_mixed_realized {n : ℕ} (P : Program X n)
    (base : X → ℝ) (left : X → I → ℝ) (right : X → J → ℝ) (mixed : X → I → J → ℝ)
    (i : I) (j : J) (curve : ℝ → ℝ → X → ℝ)
    (hcurve : ∀ x, SliceJet (fun s t => curve s t x) (base x) (left x i) (right x j) (mixed x i j))
    (hreg : P.StandardRegularAt base) (g : Fin n) :
    ∃ a l r, SliceJet (fun s t => P.eval (curve s t) g) a l r
      (deriv (leftSlope fun s t => P.eval (curve s t) g) 0) := by
  have h := evalWithInputMixed_realizes P base left right mixed i j curve hcurve
    (P.hasDerivativeDataAt_of_standardRegularAt _ hreg) g
  rw [h.mixed.deriv]
  exact ⟨_,_,_,h⟩

end

end MatrixComplexity.MemoryRecomputationAttention
