import MatrixComplexityLean.CoefficientRankIndex
import MatrixComplexityLean.DeltaBlockRankConnection
import MatrixComplexityLean.DeltaRankGrowth
import MatrixComplexityLean.VerificationAnalyticRank
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Common mixed products for a circuit computing Delta readouts

The circuit is evaluated on the sequence of normalized keys and fixed
values, queries, and gates from the lower-bound restriction. The exact
mixed derivatives of all selected outputs share one bank with at most one
term per unary gate and two per binary gate.
-/

noncomputable section

open Filter MatrixComplexity.BilinearAlgorithms
open scoped BigOperators Topology

namespace MatrixComplexity.MatrixProductVerification.AnalyticRank

variable {X I J L : Type*}

/-- The gate interpretation also works when the inputs are curves with the
specified jets. The affine input lines are one special case. -/
theorem Program.evalJet_realizes_curves {n : ℕ} (P : Program X n)
    (base : X → ℝ) (l : X → I → ℝ) (r : X → J → ℝ) (i : I) (j : J)
    (input : ℝ → ℝ → X → ℝ)
    (hinput : ∀ x, SliceJet (fun s t => input s t x) (base x) (l x i) (r x j) 0)
    (h : P.HasDerivativeDataAt base) (g : Fin n) :
    let a := P.evalJet base l r g
    SliceJet (fun s t => P.eval (input s t) g) a.value (a.left i) (a.right j) (a.mixed i j) := by
  induction P with
  | empty => exact Fin.elim0 g
  | push prev gate ih =>
    have hp : prev.HasDerivativeDataAt base := h.1
    have hprev := ih hp
    refine Fin.cases ?_ hprev g
    cases gate with
    | constant a => exact SliceJet.constant a
    | input x => exact hinput x
    | add a b => exact SliceJet.add (hprev a) (hprev b)
    | sub a b => exact SliceJet.sub (hprev a) (hprev b)
    | unary op a =>
      have hop : op.DerivativeDataAt (prev.eval base a) := h.2
      rw [← prev.evalJet_value_eq_eval base l r a] at hop
      exact SliceJet.unary op i j (hprev a) hop
    | binary op a b =>
      have hop : op.DerivativeDataAt (prev.eval base a) (prev.eval base b) := h.2
      rw [← prev.evalJet_value_eq_eval base l r a, ← prev.evalJet_value_eq_eval base l r b] at hop
      exact SliceJet.binary op i j (hprev a) (hprev b) hop

section LinearDirections

variable [AddCommGroup I] [Module ℝ I] [AddCommGroup J] [Module ℝ J]

/-- Track linear direction coefficients and a bilinear mixed coefficient. -/
private structure LinearJet (I J : Type*) [AddCommGroup I] [Module ℝ I]
    [AddCommGroup J] [Module ℝ J] where
  value : ℝ
  left : I →ₗ[ℝ] ℝ
  right : J →ₗ[ℝ] ℝ
  mixed : I →ₗ[ℝ] J →ₗ[ℝ] ℝ

namespace LinearJet

private def forget (a : LinearJet I J) : Jet I J :=
  ⟨a.value, a.left, a.right, fun i j => a.mixed i j⟩

private def constant (x : ℝ) : LinearJet I J := ⟨x, 0, 0, 0⟩

private def input (x : ℝ) (l : I →ₗ[ℝ] ℝ) (r : J →ₗ[ℝ] ℝ) : LinearJet I J :=
  ⟨x, l, r, 0⟩

private def add (a b : LinearJet I J) : LinearJet I J :=
  ⟨a.value + b.value, a.left + b.left, a.right + b.right, a.mixed + b.mixed⟩

private def sub (a b : LinearJet I J) : LinearJet I J :=
  ⟨a.value - b.value, a.left - b.left, a.right - b.right, a.mixed - b.mixed⟩

private def unary (op : Unary) (a : LinearJet I J) : LinearJet I J :=
  let d := op.first a.value
  ⟨op.value a.value, d • a.left, d • a.right,
    d • a.mixed + a.left.smulRight (op.second a.value • a.right)⟩

private def binary (op : Binary) (a b : LinearJet I J) : LinearJet I J :=
  let dx := op.dx a.value b.value
  let dy := op.dy a.value b.value
  ⟨op.value a.value b.value, dx • a.left + dy • b.left, dx • a.right + dy • b.right,
    (dx • a.mixed + dy • b.mixed) +
      (a.left.smulRight (op.dxx a.value b.value • a.right + op.dxy a.value b.value • b.right) +
        b.left.smulRight (op.dyx a.value b.value • a.right + op.dyy a.value b.value • b.right))⟩

private theorem forget_constant (x : ℝ) : (constant (I := I) (J := J) x).forget = Jet.constant x := rfl

private theorem forget_input (x : ℝ) (l : I →ₗ[ℝ] ℝ) (r : J →ₗ[ℝ] ℝ) :
    (input x l r).forget = Jet.input x l r := rfl

private theorem forget_add (a b : LinearJet I J) : (add a b).forget = a.forget.add b.forget := rfl

private theorem forget_sub (a b : LinearJet I J) : (sub a b).forget = a.forget.sub b.forget := rfl

private theorem forget_unary (op : Unary) (a : LinearJet I J) :
    (unary op a).forget = Jet.unary op a.forget := rfl

private theorem forget_binary (op : Binary) (a b : LinearJet I J) :
    (binary op a b).forget = Jet.binary op a.forget b.forget := rfl

end LinearJet

private def evalLinearJet {n : ℕ} (P : Program X n) (base : X → ℝ)
    (l : X → I →ₗ[ℝ] ℝ) (r : X → J →ₗ[ℝ] ℝ) : Fin n → LinearJet I J :=
  P.runWith LinearJet.constant (fun x => LinearJet.input (base x) (l x) (r x))
    LinearJet.add LinearJet.sub LinearJet.unary LinearJet.binary

private theorem evalLinearJet_forget {n : ℕ} (P : Program X n) (base : X → ℝ)
    (l : X → I →ₗ[ℝ] ℝ) (r : X → J →ₗ[ℝ] ℝ) (g : Fin n) :
    (evalLinearJet P base l r g).forget =
      P.evalJet base (fun x i => l x i) (fun x j => r x j) g := by
  induction P with
  | empty => exact Fin.elim0 g
  | push prev gate ih =>
    refine Fin.cases ?_ ih g
    simp only [evalLinearJet, Program.evalJet, Program.runWith, Fin.cons_zero]
    change (gate.runWith _ _ _ _ _ _ (evalLinearJet prev base l r)).forget =
      gate.runWith _ _ _ _ _ _ (prev.evalJet base (fun x i => l x i) (fun x j => r x j))
    cases gate <;> simp only [Gate.runWith, LinearJet.forget_constant, LinearJet.forget_input,
      LinearJet.forget_add, LinearJet.forget_sub, LinearJet.forget_unary, LinearJet.forget_binary, ih]

private theorem evalLinearJet_mixed_eq {n : ℕ} (P : Program X n) (base : X → ℝ)
    (l : X → I →ₗ[ℝ] ℝ) (r : X → J →ₗ[ℝ] ℝ) (g : Fin n) (i : I) (j : J) :
    (evalLinearJet P base l r g).mixed i j =
      (P.evalJet base (fun x i => l x i) (fun x j => r x j) g).mixed i j :=
  congrArg (fun a : Jet I J => a.mixed i j) (evalLinearJet_forget P base l r g)

/-- Reuse the checked common product bank, then replace its factors by their
linear extensions from basis values. Every mixed output is bilinear, so the
extended factors still compute all outputs on all pairs of directions. -/
theorem Program.exists_mixed_linearFactors {n : ℕ} (P : Program X n) (base : X → ℝ)
    (l : X → I →ₗ[ℝ] ℝ) (r : X → J →ₗ[ℝ] ℝ) (out : L → Fin n) :
    ∃ (A : Fin P.rankBudget → I →ₗ[ℝ] ℝ) (B : Fin P.rankBudget → J →ₗ[ℝ] ℝ)
      (C : Fin P.rankBudget → L → ℝ), ∀ i j o,
        (P.evalJet base (fun x i => l x i) (fun x j => r x j) (out o)).mixed i j =
          ∑ t, A t i * B t j * C t o := by
  classical
  obtain ⟨ι, terms, a, b, c, hcard, hfactor⟩ :=
    coefficientRankAtMost_mixedJet P base (fun x i => l x i) (fun x j => r x j) out
  obtain ⟨A₀, B₀, C, hterms⟩ := exists_fin_rank_terms_of_card_le terms hcard a b c
  let bI := Module.Free.chooseBasis ℝ I
  let bJ := Module.Free.chooseBasis ℝ J
  let A (t : Fin P.rankBudget) : I →ₗ[ℝ] ℝ := bI.constr ℝ (fun i => A₀ t (bI i))
  let B (t : Fin P.rankBudget) : J →ₗ[ℝ] ℝ := bJ.constr ℝ (fun j => B₀ t (bJ j))
  let D (o : L) : I →ₗ[ℝ] J →ₗ[ℝ] ℝ := ∑ t, C t o • (A t).smulRight (B t)
  have heq (o : L) : (evalLinearJet P base l r (out o)).mixed = D o := by
    apply LinearMap.ext_basis bI bJ
    intro i j
    rw [evalLinearJet_mixed_eq]
    have hf := (hfactor (bI i, bJ j, o)).trans (hterms (bI i) (bJ j) o)
    simpa [D, A, B, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hf
  refine ⟨A, B, C, ?_⟩
  intro i j o
  rw [← evalLinearJet_mixed_eq P base l r (out o) i j, heq o]
  simp [D, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, smul_eq_mul, mul_comm]

end LinearDirections
end MatrixComplexity.MatrixProductVerification.AnalyticRank

namespace MatrixComplexity.DeltaRule

open MatrixComplexity.MatrixProductVerification.AnalyticRank

variable {h s p : ℕ}

/-- Loads, source updates, and readout positions in the active restriction. -/
inductive RestrictedToken (h s : ℕ)
  | load (j : Fin s)
  | source (round : Fin h) (j : Fin s)
  | readout (round : Fin h) (i : Fin s)

/-- Scalar input coordinates of the restricted token sequence. -/
inductive RestrictedCoordinate (h s p : ℕ)
  | key (token : RestrictedToken h s) (row : RestrictionRow s p)
  | query (token : RestrictedToken h s) (row : RestrictionRow s p)
  | value (token : RestrictedToken h s) (channel : Fin s)
  | gate (token : RestrictedToken h s)

abbrev RestrictedOutput (h s : ℕ) := Fin h × Fin s × Fin s

/-- The common base input is independent of the two perturbation batches. -/
def restrictedInputBase (β η : ℝ) : RestrictedCoordinate h s p → ℝ
  | .key (.load j) row => η * coordinateVector (Sum.inl j) row
  | .key (.source _ j) row => η * coordinateVector (Sum.inl j) row
  | .key (.readout _ i) row => η * coordinateVector (readoutRow i) row
  | .query (.readout _ i) row => coordinateVector (readoutRow i) row
  | .value (.load j) c => coordinateVector j c
  | .gate _ => β
  | _ => 0

/-- The actual source and readout keys vary on the norm sphere. The remaining
input coordinates are fixed as specified by the restriction. -/
def restrictedInput (β η : ℝ) (A : QueryBatch h s p) (B : AuxBatch h s p) (x y : ℝ) :
    RestrictedCoordinate h s p → ℝ
  | .key (.source u j) row => normalizedKey η (Sum.inl j) (onAux (fun k => B u k j)) y row
  | .key (.readout u i) row => normalizedKey η (readoutRow i) (onAux (A u i)) x row
  | coord => restrictedInputBase β η coord

/-- Every key in the active sequence has the promised norm at all parameters. -/
theorem restrictedInput_key_norm (β η : ℝ) (hη : 0 ≤ η) (A : QueryBatch h s p)
    (B : AuxBatch h s p) (x y : ℝ) (t : RestrictedToken h s) :
    ‖(WithLp.toLp 2 (fun row => restrictedInput β η A B x y (.key t row)) :
      EuclideanSpace ℝ (RestrictionRow s p))‖ = η := by
  cases t with
  | load j =>
    let r : RestrictionRow s p := Sum.inl j
    have hk : (fun row => restrictedInput β η A B x y (.key (.load j) row)) =
        normalizedKey η r 0 0 := by
      funext row
      simp [restrictedInput, restrictedInputBase, r]
    rw [hk]
    exact normalizedKey_norm η hη r 0 (by simp) 0
  | source u j => exact analyticSourceKey_norm η hη (B u) j y
  | readout u i => exact analyticReadoutKey_norm η hη (A u) i x

/-- The fixed-gate and fixed-key-norm domain on the active token sequence. -/
def FixedKeyGateDomain (β η : ℝ) : Set (RestrictedCoordinate h s p → ℝ) :=
  {input | ∀ t, input (.gate t) = β ∧
    ‖(WithLp.toLp 2 (fun row => input (.key t row)) :
      EuclideanSpace ℝ (RestrictionRow s p))‖ = η}

/-- Every point on the perturbation surface satisfies the domain promise. -/
theorem restrictedInput_mem_fixedKeyGateDomain (β η : ℝ) (hη : 0 ≤ η)
    (A : QueryBatch h s p) (B : AuxBatch h s p) (x y : ℝ) :
    restrictedInput β η A B x y ∈ FixedKeyGateDomain β η :=
  fun t => ⟨rfl, restrictedInput_key_norm β η hη A B x y t⟩

private def queryEntryLinear (u : Fin h) (i : Fin s) (k : Fin p) : QueryBatch h s p →ₗ[ℝ] ℝ where
  toFun A := A u i k
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private def auxEntryLinear (u : Fin h) (k : Fin p) (j : Fin s) : AuxBatch h s p →ₗ[ℝ] ℝ where
  toFun B := B u k j
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

@[simp] private theorem queryEntryLinear_apply (u : Fin h) (i : Fin s) (k : Fin p)
    (A : QueryBatch h s p) : queryEntryLinear u i k A = A u i k := rfl

@[simp] private theorem auxEntryLinear_apply (u : Fin h) (k : Fin p) (j : Fin s)
    (B : AuxBatch h s p) : auxEntryLinear u k j B = B u k j := rfl

/-- The first `x` derivative of each coordinate is linear in the readout batch. -/
def restrictedLeftSlope (η : ℝ) : RestrictedCoordinate h s p → QueryBatch h s p →ₗ[ℝ] ℝ
  | .key (.readout u i) (.inr (.inl k)) => η • queryEntryLinear u i k
  | _ => 0

/-- The first `y` derivative of each coordinate is linear in the source batch. -/
def restrictedRightSlope (η : ℝ) : RestrictedCoordinate h s p → AuxBatch h s p →ₗ[ℝ] ℝ
  | .key (.source u j) (.inr (.inl k)) => η • auxEntryLinear u k j
  | _ => 0

private theorem sliceJet_xOnly {f : ℝ → ℝ} {a d : ℝ} (ha : f 0 = a)
    (hd : HasDerivAt f d 0) : SliceJet (fun x _ => f x) a d 0 0 := by
  refine ⟨ha, hd, hasDerivAt_const 0 (f 0), Eventually.of_forall fun _ => hd.differentiableAt, ?_⟩
  have hs : leftSlope (fun x _ => f x) = fun _ => d := funext fun _ => hd.deriv
  rw [hs]
  exact hasDerivAt_const _ _

private theorem sliceJet_yOnly {f : ℝ → ℝ} {a d : ℝ} (ha : f 0 = a)
    (hd : HasDerivAt f d 0) : SliceJet (fun _ y => f y) a 0 d 0 := by
  refine ⟨ha, hasDerivAt_const 0 (f 0), hd,
    Eventually.of_forall fun t => (hasDerivAt_const 0 (f t)).differentiableAt, ?_⟩
  have hs : leftSlope (fun _ y => f y) = fun _ => 0 :=
    funext fun t => (hasDerivAt_const 0 (f t)).deriv
  rw [hs]
  exact hasDerivAt_const _ _

/-- Each actual input coordinate has zero mixed coefficient because it varies
in at most one parameter. Its two slopes are the specified linear maps. -/
theorem restrictedInput_sliceJet (β η : ℝ) (A : QueryBatch h s p) (B : AuxBatch h s p)
    (v : RestrictedCoordinate h s p) :
    SliceJet (fun x y => restrictedInput β η A B x y v) (restrictedInputBase β η v)
      (restrictedLeftSlope η v A) (restrictedRightSlope η v B) 0 := by
  cases v with
  | query t i => cases t <;> exact SliceJet.constant _
  | value t c => cases t <;> exact SliceJet.constant _
  | gate t => exact SliceJet.constant _
  | key t row =>
    cases t with
    | load j => exact SliceJet.constant _
    | source u j =>
      let r : RestrictionRow s p := Sum.inl j
      let w : RestrictionRow s p → ℝ := onAux (fun k => B u k j)
      have hd := sliceJet_yOnly (normalizedKey_zero η r w row)
        (normalizedKey_hasDerivAt_zero η r w row)
      rcases row with k | (k | k) <;>
        simpa [restrictedInput, restrictedInputBase, restrictedLeftSlope, restrictedRightSlope,
          r, w, onAux, LinearMap.smul_apply, smul_eq_mul] using hd
    | readout u i =>
      let r : RestrictionRow s p := readoutRow i
      let w : RestrictionRow s p → ℝ := onAux (A u i)
      have hd := sliceJet_xOnly (normalizedKey_zero η r w row)
        (normalizedKey_hasDerivAt_zero η r w row)
      rcases row with k | (k | k) <;>
        simpa [restrictedInput, restrictedInputBase, restrictedLeftSlope, restrictedRightSlope,
          r, w, onAux, LinearMap.smul_apply, smul_eq_mul] using hd

/-- The common base input is part of the promised domain for every perturbation. -/
theorem restrictedInputBase_mem_fixedKeyGateDomain (β η : ℝ) (hη : 0 ≤ η) :
    restrictedInputBase (h := h) (s := s) (p := p) β η ∈ FixedKeyGateDomain β η := by
  have heq : restrictedInput β η (0 : QueryBatch h s p) (0 : AuxBatch h s p) 0 0 =
      restrictedInputBase β η := by
    funext v
    exact (restrictedInput_sliceJet β η 0 0 v).value
  rw [← heq]
  exact restrictedInput_mem_fixedKeyGateDomain β η hη 0 0 0 0

/-- Exact agreement with the ordered normalized readouts on the actual
restricted inputs, before any derivative or bilinear transformation. -/
def SolvesRestrictedReadouts {n : ℕ} (β η : ℝ) (P : Program (RestrictedCoordinate h s p) n)
    (out : RestrictedOutput h s → Fin n) : Prop :=
  ∀ (A : QueryBatch h s p) (B : AuxBatch h s p) (o : RestrictedOutput h s) (x y : ℝ),
    P.eval (restrictedInput β η A B x y) (out o) =
      analyticReadoutInOrder β η (extendRounds A) (extendRounds B) o.1.val o.2.1 o.2.2 x y

/-- A regular circuit computing all normalized readouts supplies one common
bank of linear factors for the full finite family of mixed coefficients. -/
theorem sharedProducts_of_standardProgram_correctOnRestriction {n : ℕ} (β η : ℝ)
    (P : Program (RestrictedCoordinate h s p) n) (out : RestrictedOutput h s → Fin n)
    (hregular : P.StandardRegularAt (restrictedInputBase β η))
    (hcorrect : SolvesRestrictedReadouts β η P out) :
    Nonempty (SharedProducts P.rankBudget (finiteMixedReadouts (h := h) (s := s) (p := p) β η)) := by
  let base : RestrictedCoordinate h s p → ℝ := restrictedInputBase β η
  let l : RestrictedCoordinate h s p → QueryBatch h s p →ₗ[ℝ] ℝ := restrictedLeftSlope η
  let r : RestrictedCoordinate h s p → AuxBatch h s p →ₗ[ℝ] ℝ := restrictedRightSlope η
  obtain ⟨L, R, C, hbank⟩ := P.exists_mixed_linearFactors base l r out
  have hmixed (A : QueryBatch h s p) (B : AuxBatch h s p) (o : RestrictedOutput h s) :
      finiteMixedReadouts β η A B o.1 o.2.1 o.2.2 =
        (P.evalJet base (fun v A => l v A) (fun v B => r v B) (out o)).mixed A B := by
    have hcurve := P.evalJet_realizes_curves base (fun v A => l v A) (fun v B => r v B)
      A B (restrictedInput β η A B) (restrictedInput_sliceJet β η A B)
      (P.hasDerivativeDataAt_of_standardRegularAt base hregular) (out o)
    have heq : (fun x y => P.eval (restrictedInput β η A B x y) (out o)) =
        analyticReadoutInOrder β η (extendRounds A) (extendRounds B) o.1.val o.2.1 o.2.2 :=
      funext fun x => funext fun y => hcorrect A B o x y
    have hd := hcurve.mixed.deriv
    rw [heq] at hd
    exact hd
  refine ⟨⟨L, R, fun t u i c => C t (u, i, c), ?_⟩⟩
  intro A B
  funext u i c
  have hb := (hmixed A B (u, i, c)).trans (hbank A B (u, i, c))
  have hs (t : Fin P.rankBudget) :
      (((L t A * R t B) • (fun v j k => C t (v, j, k) : ReadBatch h s)) u i c) =
        L t A * R t B * C t (u, i, c) := rfl
  simp only [Finset.sum_apply, Matrix.sum_apply]
  exact hb.trans (Finset.sum_congr rfl fun t _ => (hs t).symm)

/-- An elementary finite lower bound on the nonlinear gate count. -/
theorem restrictedReadouts_nonlinearCount_lowerBound {n : ℕ} (β η : ℝ)
    (P : Program (RestrictedCoordinate h s p) n) (out : RestrictedOutput h s → Fin n)
    (hregular : P.StandardRegularAt (restrictedInputBase β η))
    (hcorrect : SolvesRestrictedReadouts β η P out)
    (hα : β * η ^ 2 ≠ 0) (hlambda : 1 - β * η ^ 2 ≠ 0) (hs : 0 < s) :
    h * s * p ≤ 2 * P.nonlinearCount := by
  obtain ⟨D⟩ := sharedProducts_of_standardProgram_correctOnRestriction β η P out hregular hcorrect
  exact (mixedReadout_sharedProducts_lowerBound β η hα hlambda hs D).trans
    P.rankBudget_le_twice_nonlinearCount

/-- The stronger finite gate inequality takes a single-product tensor-power
rank lower bound as its exponent input. -/
theorem restrictedReadouts_amortized_gate_lowerBound {n : ℕ} (β η : ℝ)
    (P : Program (RestrictedCoordinate h s p) n) (out : RestrictedOutput h s → Fin n)
    (hregular : P.StandardRegularAt (restrictedInputBase β η))
    (hcorrect : SolvesRestrictedReadouts β η P out)
    (hα : β * η ^ 2 ≠ 0) (hlambda : 1 - β * η ^ 2 ≠ 0) (hh : 0 < h) (base : ℝ)
    (hlower : ∀ k r : ℕ, CoefficientRankAtMost (coefficientTensor
      (matrixProductPairing (K := ℝ) (m := s ^ (k + 1)) (n := p ^ (k + 1))
        (p := s ^ (k + 1)))) r → base ^ (k + 1) ≤ (r : ℝ)) :
    (h : ℝ) * (base - 1) ≤ 2 * (P.nonlinearCount : ℝ) := by
  obtain ⟨D⟩ := sharedProducts_of_standardProgram_correctOnRestriction β η P out hregular hcorrect
  exact (mixedReadout_amortizedLowerBound_of_powerBounds β η hα hlambda hh D base hlower).trans
    (by exact_mod_cast P.rankBudget_le_twice_nonlinearCount)

/-- The circuit also gives exact rectangular rank growth at all sizes, with
the ceiling batch count as the geometric growth base. -/
theorem exists_rectangularDecomposition_of_restrictedReadouts {n : ℕ} (β η : ℝ)
    (P : Program (RestrictedCoordinate h s p) n) (out : RestrictedOutput h s → Fin n)
    (hregular : P.StandardRegularAt (restrictedInputBase β η))
    (hcorrect : SolvesRestrictedReadouts β η P out) (hα : β * η ^ 2 ≠ 0)
    (hlambda : 1 - β * η ^ 2 ≠ 0) (hh : 0 < h) (hs : 1 < s)
    {a : ℝ} (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ (p : ℝ)) {N : ℕ} (hN : 1 < N) :
    ∃ R : ℕ, Nonempty (CoefficientDecomposition
      (rectangularCoefficients (I := Fin N) (J := Fin ⌈(N : ℝ) ^ a⌉₊) (K := Fin N)) (Fin R)) ∧
      (R : ℝ) ≤ (P.rankBudget : ℝ) * (N : ℝ) ^
        (Real.log (amortizedBatchCount h P.rankBudget : ℝ) / Real.log (s : ℝ)) := by
  obtain ⟨D⟩ := sharedProducts_of_standardProgram_correctOnRestriction β η P out hregular hcorrect
  let q := amortizedBatchCount h P.rankBudget
  have hspos : 0 < s := zero_lt_one.trans hs
  have hp' : (0 : ℝ) < p := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hspos) a).trans_le hp
  have hppos : 0 < p := Nat.cast_pos.mp hp'
  have hrank : 0 < P.rankBudget :=
    (Nat.mul_pos (Nat.mul_pos hh hspos) hppos).trans_le
      (mixedReadout_sharedProducts_lowerBound β η hα hlambda hspos D)
  have hcap : P.rankBudget ≤ q * h := amortizedBatchCount_capacity h P.rankBudget hh
  have hq : 0 < q := by
    by_contra! hn
    have hz : q = 0 := Nat.eq_zero_of_le_zero hn
    rw [hz, zero_mul] at hcap
    exact hrank.not_ge hcap
  let C := batchedCoefficientDecomposition_of_sharedProducts
    (sharedProducts_batchProducts_of_readouts β η hα hlambda D)
  exact exists_rectangularDecomposition_of_batchedCoefficientPowers hh hs hq hcap C ha hp hN

end MatrixComplexity.DeltaRule
