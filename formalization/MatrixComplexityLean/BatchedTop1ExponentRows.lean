import Mathlib.Algebra.Field.ZMod
import MatrixComplexityLean.BatchedTop1ComparisonLowerBound
import MatrixComplexityLean.BatchedTop1LogDerivatives
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Independent leading exponent rows of a translated orthant path

A trivial parity kernel gives full row span over `ZMod 2`. A subset of the
actual test rows forms a basis. Its integer determinant is nonzero modulo
two, so the real matrix of the same exponent differences is nonsingular.
-/

noncomputable section

namespace MatrixComplexity.BatchedTop1

open Filter MatrixProductVerification MatrixProductVerification.AnalyticRank Set SignType
open scoped BigOperators Topology

variable {C L : Type*} [Fintype C] [Fintype L]

theorem parity_row_span_eq_top (row : C → L → ZMod 2)
    (hkernel : ∀ flip : L → ZMod 2, (∀ i, ∑ j, row i j * flip j = 0) → flip = 0) :
    Submodule.span (ZMod 2) (Set.range row) = ⊤ := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let A : Matrix C L (ZMod 2) := Matrix.of row
  have hInjective : Function.Injective A.mulVecLin := by
    intro a b hab
    apply sub_eq_zero.mp
    apply hkernel (a - b)
    intro i
    have hi := congrFun hab i
    change (∑ j, row i j * a j) = (∑ j, row i j * b j) at hi
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hi, sub_self]
  apply Submodule.eq_top_of_finrank_eq
  calc
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range row)) = A.rank :=
      A.rank_eq_finrank_span_row.symm
    _ = Module.finrank (ZMod 2) (L → ZMod 2) := LinearMap.finrank_range_of_inj hInjective

/-- A parity signature with trivial kernel contains a square family of
independent rows selected by an injection into the original row indices. -/
theorem exists_independent_parity_rows (row : C → L → ZMod 2)
    (hkernel : ∀ flip : L → ZMod 2, (∀ i, ∑ j, row i j * flip j = 0) → flip = 0) :
    ∃ select : L ↪ C, LinearIndependent (ZMod 2) (fun i => row (select i)) := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfull := parity_row_span_eq_top row hkernel
  obtain ⟨κ, a, ha, hspan, hindependent⟩ := exists_linearIndependent' (ZMod 2) row
  letI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  let basis : Module.Basis κ (ZMod 2) (L → ZMod 2) :=
    Module.Basis.mk hindependent (le_of_eq (hspan.trans hfull).symm)
  have hcard : Fintype.card L = Fintype.card κ :=
    (Module.finrank_eq_card_basis (Pi.basisFun (ZMod 2) L)).symm.trans (Module.finrank_eq_card_basis basis)
  let reindex : L ≃ κ := Fintype.equivOfCardEq hcard
  let select : L ↪ C := ⟨a ∘ reindex, ha.comp reindex.injective⟩
  exact ⟨select, hindependent.comp reindex reindex.injective⟩

/-- A square integer matrix with independent reductions modulo two has
nonzero determinant after casting the entries to the reals. -/
theorem real_det_ne_zero_of_modTwo_independent [DecidableEq L] (E : Matrix L L ℤ)
    (hindependent : LinearIndependent (ZMod 2) (fun i j => (E i j : ZMod 2))) :
    (Matrix.of (fun i j => (E i j : ℝ)) : Matrix L L ℝ).det ≠ 0 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let E₂ := (Int.castRingHom (ZMod 2)).mapMatrix E
  have hu : IsUnit E₂ := (Matrix.linearIndependent_rows_iff_isUnit).mp hindependent
  have hmod : ((E.det : ℤ) : ZMod 2) ≠ 0 := by
    change (Int.castRingHom (ZMod 2)) E.det ≠ 0
    rw [RingHom.map_det]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hint : E.det ≠ 0 := fun h => hmod (by simp [h])
  change ((Int.castRingHom ℝ).mapMatrix E).det ≠ 0
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.mpr hint

/-- An integer row family with trivial parity kernel contains an actual
square subfamily with nonzero real determinant. -/
theorem exists_nonsingular_exponent_rows [DecidableEq L] (exponent : C → L → ℤ)
    (hkernel : ∀ flip : L → ZMod 2, (∀ i, ∑ j, (exponent i j : ZMod 2) * flip j = 0) → flip = 0) :
    ∃ select : L ↪ C, LinearIndependent (ZMod 2) (fun i j => (exponent (select i) j : ZMod 2)) ∧
      (Matrix.of (fun i j => (exponent (select i) j : ℝ)) : Matrix L L ℝ).det ≠ 0 := by
  obtain ⟨select, hindependent⟩ := exists_independent_parity_rows (fun i j => (exponent i j : ZMod 2)) hkernel
  exact ⟨select, hindependent, real_det_ne_zero_of_modTwo_independent (fun i j => exponent (select i) j) hindependent⟩

/-- Correctness of the actual accepting tree makes the simultaneous
parity kernel of its reflected test certificates trivial. -/
theorem translatedOrthant_parity_kernel_trivial {X : Type*}
    (tree : ArithmeticDecisionTree X 0) (path : ArithmeticPath X)
    (hpath : path ∈ tree.paths .empty []) (corner slack : L → ℝ) (hpos : ∀ j, 0 < slack j)
    (claimInput : (L → ℝ) → X → ℝ) {U : Set (L → ℝ)}
    (hcorrect : ∀ z ∈ U, tree.accepts .empty (claimInput z) ↔ ∀ j, corner j ≤ z j)
    (hregion : ∀ flip : L → ZMod 2, reflectedClaim corner slack flip ∈ U)
    (hregular : ∀ flip : L → ZMod 2,
      path.program.StandardRegularAt (claimInput (reflectedClaim corner slack flip)))
    (row : Fin path.tests.length → L → ZMod 2)
    (hsign : ∀ (flip : L → ZMod 2) (i : Fin path.tests.length), (∑ j, row i j * flip j) = 0 →
      (path.tests.get i).sign.holds ((path.tests.get i).difference
        (path.program.eval (claimInput (reflectedClaim corner slack flip))))) :
    ∀ flip : L → ZMod 2, (∀ i, ∑ j, row i j * flip j = 0) → flip = 0 := by
  intro flip hk
  let input := claimInput (reflectedClaim corner slack flip)
  have hreal : path.realized input := by
    refine ⟨hregular flip, ?_⟩
    intro test htest
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp htest
    exact hsign flip i (hk i)
  have haccept : tree.accepts .empty input :=
    ((tree.accepts_iff_exists_path .empty input []).mpr ⟨path, hpath, hreal⟩).1
  exact (reflectedClaim_in_orthant_iff corner slack flip hpos).mp ((hcorrect _ (hregion flip)).mp haccept)

/-- Select actual active path tests whose integer exponent matrix is
nonsingular over the reals. Inactive tests can only have zero exponent rows. -/
theorem exists_active_nonsingular_exponent_rows [DecidableEq L] (exponent : C → L → ℤ)
    (active : C → Prop) (hzero : ∀ i, ¬ active i → exponent i = 0)
    (hkernel : ∀ flip : L → ZMod 2, (∀ i, ∑ j, (exponent i j : ZMod 2) * flip j = 0) → flip = 0) :
    ∃ select : L ↪ {i : C // active i},
      LinearIndependent (ZMod 2) (fun i j => (exponent (select i).val j : ZMod 2)) ∧
      (Matrix.of (fun i j => (exponent (select i).val j : ℝ)) : Matrix L L ℝ).det ≠ 0 := by
  classical
  obtain ⟨select, hIndependent, hdet⟩ := exists_nonsingular_exponent_rows exponent hkernel
  have hactive (i : L) : active (select i) := by
    by_contra hn
    have hrow := hzero (select i) hn
    apply LinearIndependent.ne_zero i hIndependent
    funext j
    simp [hrow]
  let selectActive : L ↪ {i : C // active i} :=
    ⟨fun i => ⟨select i, hactive i⟩, fun _ _ h => select.injective (congrArg Subtype.val h)⟩
  exact ⟨selectActive, hIndependent, hdet⟩

open scoped Classical in
/-- The test's signed exponent row. An identically zero numerator gives the
zero row and supplies no constraint on reflections. -/
def integerLeadingExponentRow (numerator : MvPolynomial L ℝ) (β γ : L →₀ ℕ) : L → ℤ :=
  if numerator = 0 then 0 else fun j => (β j : ℤ) - (γ j : ℤ)

private theorem eventually_integerExponent_preserves_fraction_sign (p q : MvPolynomial L ℝ)
    (weight : L → ℕ) (β γ : L →₀ ℕ) (hβ : p ≠ 0 → IsLeadingSlackMonomial p weight β)
    (hγ : IsLeadingSlackMonomial q weight γ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ flip : L → ZMod 2,
      (∑ j, (integerLeadingExponentRow p β γ j : ZMod 2) * flip j) = 0 →
        sign (reflectedFractionValue p q weight flip t) = sign (reflectedFractionValue p q weight 0 t) := by
  classical
  by_cases h : p = 0
  · exact Eventually.of_forall fun _ _ _ => by simp [h, reflectedFractionValue]
  · refine (eventually_rationalReflection_of_leading p q weight β γ (hβ h) hγ).mono fun _ ht flip hk =>
      (ht flip).2.2 ?_
    simpa only [integerLeadingExponentRow, if_neg h, Int.cast_sub, Int.cast_natCast] using hk

/-- On a fixed rational accepting path, one can select one nonzero
comparison fraction for each slack coordinate such that the real matrix
of their leading exponent differences is nonsingular. The hypothesis on
the path refers to the common positive-power tail before reflection. -/
theorem exists_selected_rationalPathExponentRows {X : Type*} [DecidableEq L]
    (tree : ArithmeticDecisionTree X 0) (path : ArithmeticPath X)
    (hpath : path ∈ tree.paths .empty []) (hr : IsRationalProgram path.program)
    (corner : L → ℝ) (claimInput : (L → ℝ) → X → ℝ) (chart : X → MvPolynomial L ℝ)
    (hchart : ∀ s, polynomialInputValue chart s = claimInput (corner + s))
    {U : Set (L → ℝ)} (hU : IsOpen U) (hcorner : corner ∈ U)
    (hcorrect : ∀ z ∈ U, tree.accepts .empty (claimInput z) ↔ ∀ j, corner j ≤ z j)
    (weight : L → ℕ) (hweight : ∀ j, 0 < weight j) (β γ : Fin path.tests.length → L →₀ ℕ)
    (hβ : ∀ i, (rationalPathTest chart path i).num ≠ 0 →
      IsLeadingSlackMonomial (rationalPathTest chart path i).num weight (β i))
    (hγ : ∀ i, IsLeadingSlackMonomial (rationalPathTest chart path i).den weight (γ i))
    (hreg : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ flip : L → ZMod 2,
      path.program.StandardRegularAt (polynomialInputValue chart (reflectedPowerSlack weight flip t)))
    (hreal : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      path.realized (polynomialInputValue chart (reflectedPowerSlack weight 0 t))) :
    ∃ select : L ↪ {i : Fin path.tests.length // (rationalPathTest chart path i).num ≠ 0},
      (Matrix.of (fun i j => (β (select i).val j : ℝ) - (γ (select i).val j : ℝ)) : Matrix L L ℝ).det ≠ 0 := by
  classical
  let p (i : Fin path.tests.length) := (rationalPathTest chart path i).num
  let q (i : Fin path.tests.length) := (rationalPathTest chart path i).den
  let exponent (i : Fin path.tests.length) := integerLeadingExponentRow (p i) (β i) (γ i)
  have hfraction : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (i : Fin path.tests.length) (flip : L → ZMod 2),
      (∑ j, (exponent i j : ZMod 2) * flip j) = 0 →
        sign (reflectedFractionValue (p i) (q i) weight flip t) =
          sign (reflectedFractionValue (p i) (q i) weight 0 t) :=
    eventually_all.mpr fun i =>
      eventually_integerExponent_preserves_fraction_sign (p i) (q i) weight (β i) (γ i) (hβ i) (hγ i)
  obtain ⟨δ, hδ, hregion⟩ := exists_reflectedClaim_mem_of_isOpen corner hU hcorner
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, t ^ weight j < δ := by
    apply eventually_all.mpr
    intro j
    have hc : ContinuousAt (fun t : ℝ => t ^ weight j) 0 := (continuous_id.pow _).continuousAt
    have ht : Tendsto (fun t : ℝ => t ^ weight j) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ weight j)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    rw [zero_pow (hweight j).ne'] at ht
    exact Filter.Tendsto.eventually_lt_const hδ ht
  have hpositive : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, htFrac, htReg, htReal, htSmall, htPos⟩ :=
    (hfraction.and (hreg.and (hreal.and (hsmall.and hpositive)))).exists
  let slack (j : L) := t ^ weight j
  have hinput (flip : L → ZMod 2) :
      polynomialInputValue chart (reflectedPowerSlack weight flip t) =
        claimInput (reflectedClaim corner slack flip) :=
    (hchart _).trans (congrArg claimInput (reflectedClaim_eq_add_reflectedPowerSlack corner weight flip t).symm)
  have hTestEval (i : Fin path.tests.length) (flip : L → ZMod 2) :
      reflectedFractionValue (p i) (q i) weight flip t =
        (path.tests.get i).difference (path.program.eval (claimInput (reflectedClaim corner slack flip))) := by
    have hre := rationalPathTest_represents chart path _ hr (htReg flip) i
    apply (div_eq_iff (isUnit_iff_ne_zero.mp hre.1)).mpr
    simpa only [hinput flip] using hre.2.symm
  have hsign (flip : L → ZMod 2) (i : Fin path.tests.length) (hk : (∑ j, (exponent i j : ZMod 2) * flip j) = 0) :
      (path.tests.get i).sign.holds ((path.tests.get i).difference
        (path.program.eval (claimInput (reflectedClaim corner slack flip)))) := by
    have heq := htFrac i flip hk
    rw [hTestEval i flip, hTestEval i 0] at heq
    have hActual : path.realized (claimInput (reflectedClaim corner slack 0)) := hinput 0 ▸ htReal
    exact (pathSign_holds_iff_of_sign_eq _ heq).mpr (hActual.2 _ (List.get_mem _ _))
  have hk := translatedOrthant_parity_kernel_trivial tree path hpath corner slack
    (fun j => pow_pos htPos _) claimInput hcorrect
    (hregion slack (fun j => ⟨pow_pos htPos _, htSmall j⟩))
    (fun flip => hinput flip ▸ htReg flip) (fun i j => (exponent i j : ZMod 2)) hsign
  have hz (i : Fin path.tests.length) (h : ¬ (p i ≠ 0)) : exponent i = 0 := by
    simp only [exponent, integerLeadingExponentRow, if_pos (not_ne_iff.mp h)]
  obtain ⟨select, _, hdet⟩ := exists_active_nonsingular_exponent_rows exponent (fun i => p i ≠ 0) hz hk
  have heq : ((fun i j => (exponent (select i).val j : ℝ)) : Matrix L L ℝ) =
      fun i j => (β (select i).val j : ℝ) - (γ (select i).val j : ℝ) := by
    funext i j
    simp only [exponent, integerLeadingExponentRow, if_neg (select i).property, Int.cast_sub, Int.cast_natCast]
  exact ⟨select, heq ▸ hdet⟩

/-- Correctness of the rational orthant tree supplies one fixed path and a
selected square logarithmic Jacobian with an invertible exponent limit. -/
theorem translatedOrthant_exists_nonsingular_slackJacobian {X : Type*} [Fintype X] [DecidableEq L]
    (tree : ArithmeticDecisionTree X 0) (hrational : IsRationalDecisionTree tree)
    (corner : L → ℝ) (claimInput : (L → ℝ) → X → ℝ) (chart : X → MvPolynomial L ℝ)
    (hchart : ∀ s, polynomialInputValue chart s = claimInput (corner + s))
    {U : Set (L → ℝ)} (hU : IsOpen U) (hcorner : corner ∈ U)
    (hcorrect : ∀ z ∈ U, tree.accepts .empty (claimInput z) ↔ ∀ j, corner j ≤ z j) :
    ∃ (tail : RationalOrthantPathTail tree chart claimInput U)
      (select : L ↪ {i : Fin tail.path.tests.length // (rationalPathTest chart tail.path i).num ≠ 0}),
      let E : Matrix L L ℝ := fun i j => (tail.leadN (select i).val j : ℝ) - (tail.leadD (select i).val j : ℝ)
      let J : ℝ → Matrix L L ℝ := fun t i j =>
        slackLogDerivative (rationalPathTestValue chart tail.path (select i).val) j
          (unsignedPowerSlack tail.weight t)
      E.det ≠ 0 ∧ Tendsto J (𝓝[>] (0 : ℝ)) (𝓝 E) ∧
        (∀ᶠ t in 𝓝[>] (0 : ℝ), (J t).det ≠ 0) ∧
        Tendsto (fun t => (J t)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 (E⁻¹)) := by
  obtain ⟨tail⟩ := translatedOrthant_rational_path_on_tail tree hrational corner claimInput chart hchart hU hcorner hcorrect
  obtain ⟨select, hdet⟩ := exists_selected_rationalPathExponentRows tree tail.path tail.path_mem tail.rational
    corner claimInput chart hchart hU hcorner hcorrect tail.weight tail.weight_pos tail.leadN tail.leadD
    tail.numerator_leading tail.denominator_leading tail.regular_on_tail tail.realized_on_tail
  have hregular : ∀ᶠ t in 𝓝[>] (0 : ℝ), tail.path.program.StandardRegularAt
      (polynomialInputValue chart (unsignedPowerSlack tail.weight t)) :=
    tail.regular_on_tail.mono fun t ht => by simpa only [reflectedPowerSlack_zero] using ht 0
  have hlim := tendsto_rationalPathSlackJacobian chart tail.path (fun i => (select i).val) tail.rational tail.weight
    (fun i => tail.leadN (select i).val) (fun i => tail.leadD (select i).val)
    (fun i => tail.numerator_leading (select i).val (select i).property)
    (fun i => tail.denominator_leading (select i).val) hregular
  exact ⟨tail, select, hdet, hlim, eventually_jacobian_det_ne_zero_and_tendsto_inv hlim hdet⟩

end MatrixComplexity.BatchedTop1
