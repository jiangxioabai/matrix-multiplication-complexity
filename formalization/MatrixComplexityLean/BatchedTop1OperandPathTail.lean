import MatrixComplexityLean.BatchedTop1ExponentRows
import MatrixComplexityLean.BatchedTop1OperandNormalization

/-!
# The reflected accepting path at generic operands

The finite family is constructed from complete polynomial input charts
before the operands are fixed. The leading coefficients selected from this
family persist at one base in the open graph patch. The same data control
the actual accepting path, all reflections and the selected exponent rows.
-/

noncomputable section

namespace MatrixComplexity.BatchedTop1

open Filter Set SignType MatrixProductVerification MatrixProductVerification.AnalyticRank
open scoped BigOperators ContDiff Topology

variable {X A L : Type*} [Fintype A] [Fintype L]

private theorem operandCoefficientPolynomial_ne_zero {p : MvPolynomial (L ⊕ A) ℝ} (hp : p ≠ 0) :
    operandCoefficientPolynomial p ≠ 0 := by
  intro he
  apply hp
  apply (MvPolynomial.sumAlgEquiv ℝ L A).injective
  simpa only [map_zero] using! he

private theorem specializeOperandPolynomial_zero (x : A → ℝ) :
    specializeOperandPolynomial (operandCoefficientPolynomial (0 : MvPolynomial (L ⊕ A) ℝ)) x = 0 := by
  simp only [operandCoefficientPolynomial, specializeOperandPolynomial, map_zero]

private def HasPreservedLeading (p : MvPolynomial (L ⊕ A) ℝ) (weight : L → ℕ) (β : L →₀ ℕ)
    (base : A → ℝ) : Prop :=
  IsOperandSlackLeading (operandCoefficientPolynomial p) weight β ∧
    MvPolynomial.eval base ((operandCoefficientPolynomial p).coeff β) ≠ 0

private theorem HasPreservedLeading.specialize {p : MvPolynomial (L ⊕ A) ℝ} {weight : L → ℕ}
    {β : L →₀ ℕ} {base : A → ℝ} (h : HasPreservedLeading p weight β base) :
    IsLeadingSlackMonomial (specializeOperandPolynomial (operandCoefficientPolynomial p) base) weight β :=
  leadingSlackMonomial_specialize _ weight β h.1 base h.2

private theorem exists_operandBase_for_fractions {C : Type*} [Fintype C]
    (p q : C → MvPolynomial (L ⊕ A) ℝ) (hq : ∀ i, q i ≠ 0)
    {U : Set (A → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (weight : L → ℕ) (β γ : C → L →₀ ℕ) (base : A → ℝ),
      base ∈ U ∧ (∀ j, 0 < weight j) ∧
      (∀ i, p i ≠ 0 → HasPreservedLeading (p i) weight (β i) base) ∧
      ∀ i, HasPreservedLeading (q i) weight (γ i) base := by
  classical
  let all : C ⊕ C → MvPolynomial (L ⊕ A) ℝ := Sum.elim p q
  let Nonzero := {i : C ⊕ C // all i ≠ 0}
  letI : Fintype Nonzero := Fintype.ofFinite _
  obtain ⟨weight, leading, base, hb, hpos, hlead, hcoeff⟩ := exists_operandBase_preserving_leading
    (fun i : Nonzero => operandCoefficientPolynomial (all i.val))
    (fun i => operandCoefficientPolynomial_ne_zero i.property) hU hne
  let β (i : C) := if h : p i ≠ 0 then leading ⟨.inl i, h⟩ else 0
  let γ (i : C) := leading ⟨.inr i, hq i⟩
  refine ⟨weight, β, γ, base, hb, hpos, ?_, fun i => ⟨hlead ⟨.inr i, hq i⟩, hcoeff ⟨.inr i, hq i⟩⟩⟩
  intro i hi
  dsimp only [β]
  rw [dif_pos hi]
  exact ⟨hlead ⟨.inl i, hi⟩, hcoeff ⟨.inl i, hi⟩⟩

private theorem sign_div_eq_mul_sign (a b : ℝ) : sign (a / b) = sign a * sign b := by
  rw [div_eq_mul_inv, sign_mul]
  rcases lt_trichotomy b 0 with h | rfl | h
  · rw [sign_neg (inv_lt_zero.mpr h), sign_neg h]
  · rw [inv_zero]
  · rw [sign_pos (inv_pos.mpr h), sign_pos h]

private theorem eventually_fraction_reflections {C : Type*} [Fintype C]
    (p q : C → MvPolynomial L ℝ) (weight : L → ℕ) (β γ : C → L →₀ ℕ)
    (hβ : ∀ i, p i ≠ 0 → IsLeadingSlackMonomial (p i) weight (β i))
    (hγ : ∀ i, IsLeadingSlackMonomial (q i) weight (γ i)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (i : C) (flip : L → ZMod 2),
      MvPolynomial.eval (reflectedPowerSlack weight flip t) (q i) ≠ 0 ∧
      (reflectedFractionValue (p i) (q i) weight flip t ≠ 0 ↔ p i ≠ 0) ∧
      ((∑ j, (integerLeadingExponentRow (p i) (β i) (γ i) j : ZMod 2) * flip j) = 0 →
        sign (reflectedFractionValue (p i) (q i) weight flip t) =
          sign (reflectedFractionValue (p i) (q i) weight 0 t)) ∧
      sign (reflectedFractionValue (p i) (q i) weight 0 t) =
        sign ((p i).coeff (β i)) * sign ((q i).coeff (γ i)) := by
  classical
  apply eventually_all.mpr
  intro i
  by_cases hi : p i = 0
  · exact (eventually_eval_reflectedPowerSlack_ne_zero (q i) weight (γ i) (hγ i)).mono
      fun _ ht flip => ⟨ht flip, by simp [hi, reflectedFractionValue],
        fun _ => by simp [hi, reflectedFractionValue], by simp [hi, reflectedFractionValue]⟩
  · filter_upwards [eventually_rationalReflection_of_leading (p i) (q i) weight (β i) (γ i) (hβ i hi) (hγ i),
      eventually_sign_reflectedPowerSlack (p i) weight (β i) (hβ i hi),
      eventually_sign_reflectedPowerSlack (q i) weight (γ i) (hγ i)] with t ht hn hd
    intro flip
    obtain ⟨hden, hnonzero, hs⟩ := ht flip
    refine ⟨hden, ⟨fun _ => hi, fun _ => hnonzero⟩, fun hk => hs ?_, ?_⟩
    · simpa only [integerLeadingExponentRow, if_neg hi, Int.cast_sub, Int.cast_natCast] using hk
    · simp only [reflectedFractionValue, sign_div_eq_mul_sign, hn 0, hd 0, monomialPhase_zero_flip, mul_one]

private theorem eventually_small_operandPath_slacks (weight : L → ℕ) (hweight : ∀ j, 0 < weight j)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, 0 < t ^ weight j ∧ t ^ weight j < δ := by
  apply eventually_all.mpr
  intro j
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hc : ContinuousAt (fun t : ℝ => t ^ weight j) 0 := (continuous_id.pow _).continuousAt
  have ht : Tendsto (fun t : ℝ => t ^ weight j) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ weight j)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [zero_pow (hweight j).ne'] at ht
  exact (hp.and (Filter.Tendsto.eventually_lt_const hδ ht)).mono fun t h => ⟨pow_pos h.1 _, h.2⟩

/-- A single path and its independent tests on the reflected curve, with
leading terms computed before the operands are specialized. -/
structure OperandOrthantPathTail [DecidableEq L] (tree : ArithmeticDecisionTree X 0)
    (chart : X → MvPolynomial (L ⊕ A) ℝ) (U : Set (A → ℝ)) where
  base : A → ℝ
  base_mem : base ∈ U
  path : ArithmeticPath X
  path_mem : path ∈ tree.paths .empty []
  rational : IsRationalProgram path.program
  weight : L → ℕ
  weight_pos : ∀ j, 0 < weight j
  select : L ↪ Fin path.tests.length
  leadN : L → L →₀ ℕ
  leadD : L → L →₀ ℕ
  numerator_leading : ∀ i,
    IsOperandSlackLeading (operandCoefficientPolynomial (rationalPathTest chart path (select i)).num)
      weight (leadN i)
  denominator_leading : ∀ i,
    IsOperandSlackLeading (operandCoefficientPolynomial (rationalPathTest chart path (select i)).den)
      weight (leadD i)
  numerator_coefficient_ne_zero : ∀ i, MvPolynomial.eval base
    ((operandCoefficientPolynomial (rationalPathTest chart path (select i)).num).coeff (leadN i)) ≠ 0
  denominator_coefficient_ne_zero : ∀ i, MvPolynomial.eval base
    ((operandCoefficientPolynomial (rationalPathTest chart path (select i)).den).coeff (leadD i)) ≠ 0
  exponent_det_ne_zero : (Matrix.of (fun i j => (leadN i j : ℝ) - (leadD i j : ℝ))).det ≠ 0
  regular_on_tail : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ flip : L → ZMod 2,
    path.program.StandardRegularAt (polynomialInputValue chart (Sum.elim (reflectedPowerSlack weight flip t) base))
  realized_on_tail : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    path.realized (polynomialInputValue chart (Sum.elim (unsignedPowerSlack weight t) base))
  selected_nonzero_on_tail : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i,
    operandSlackPathTestValue chart path (select i) weight (base, t) ≠ 0

/-- Select the generic operands and common weights before running the tree.
The accepting path inherits the same weights and its selected tests retain
the original leading coefficients as functions of the operands. -/
theorem translatedOrthant_register_tail [DecidableEq L]
    (tree : ArithmeticDecisionTree X 0) (hrational : IsRationalDecisionTree tree)
    (chart : X → MvPolynomial (L ⊕ A) ℝ) (corner : (A → ℝ) → L → ℝ)
    (claimInput : (A → ℝ) → (L → ℝ) → X → ℝ) (region : (A → ℝ) → Set (L → ℝ))
    (hchart : ∀ x s, polynomialInputValue chart (Sum.elim s x) = claimInput x (corner x + s))
    {U : Set (A → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hregion : ∀ x ∈ U, IsOpen (region x) ∧ corner x ∈ region x)
    (codes : Finset ℝ)
    (hruns : ∀ x ∈ U, ∀ z ∈ region x, (∀ j, corner x j ≤ z j) →
      tree.accepts .empty (claimInput x z))
    (hsep : ∀ x ∈ U, ∀ z ∈ region x, ∀ v ∈ region x,
      ∀ P ∈ tree.paths .empty [], P.realized (claimInput x z) → P.realized (claimInput x v) →
      (∀ i, ∀ c ∈ codes, P.program.eval (claimInput x z) i = c →
        P.program.eval (claimInput x v) i = c) →
      (∀ j, corner x j ≤ z j) → ∀ j, corner x j ≤ v j) :
    Nonempty (OperandOrthantPathTail tree chart U) := by
  classical
  let canRun (path : ArithmeticPath X) :=
    ∃ point : L ⊕ A → ℝ, path.program.StandardRegularAt (polynomialInputValue chart point)
  let eligible := (tree.paths .empty []).toFinset.filter canRun
  let C := Σ path : ↥eligible, RationalPathIndex path.val ⊕ (Fin path.val.registers × ↥codes)
  letI : Fintype C := by
    dsimp [C]
    infer_instance
  -- Keep zero tests of all possible output codes in the auxiliary family.
  -- They are never used as rows of the exponent matrix or charged to the path.
  let family (i : C) : SlackFraction (L ⊕ A) := Sum.elim (rationalPathFraction chart i.1.val)
    (fun b => let f := rationalRegisters chart i.1.val.program b.1
              ⟨f.num - MvPolynomial.C b.2.val * f.den, f.den⟩) i.2
  have hden (i : C) : (family i).den ≠ 0 := by
    have hi : i.1.val ∈ (tree.paths .empty []).toFinset.filter canRun := i.1.property
    obtain ⟨hm, ⟨point, hreg⟩⟩ := Finset.mem_filter.mp hi
    have hr := rationalProgram_of_mem_rationalTree_path tree hrational .empty trivial []
      i.1.val (List.mem_toFinset.mp hm)
    rcases i with ⟨z,k|k⟩
    · exact rationalPathFraction_den_ne_zero chart z.val point hr hreg k
    · exact rationalPathFraction_den_ne_zero chart z.val point hr hreg (.inl k.1)
  obtain ⟨weight, β, γ, base, hb, hpos, hnum, hdenLead⟩ :=
    exists_operandBase_for_fractions (fun i => (family i).num) (fun i => (family i).den) hden hU hne
  let p (i : C) := specializeOperandPolynomial (operandCoefficientPolynomial (family i).num) base
  let q (i : C) := specializeOperandPolynomial (operandCoefficientPolynomial (family i).den) base
  have hnumOriginal (i : C) (hp : p i ≠ 0) : (family i).num ≠ 0 := by
    intro he
    exact hp (by simpa only [p, he] using specializeOperandPolynomial_zero (L := L) base)
  have hfractions := eventually_fraction_reflections p q weight β γ
    (fun i hi => (hnum i (hnumOriginal i hi)).specialize) (fun i => (hdenLead i).specialize)
  obtain ⟨δ, hδ, hreflection⟩ := exists_reflectedClaim_mem_of_isOpen (corner base)
    (hregion base hb).1 (hregion base hb).2
  obtain ⟨t, hfrac, ht⟩ := (hfractions.and (eventually_small_operandPath_slacks weight hpos δ hδ)).exists
  let slack (j : L) := t ^ weight j
  have hinRegion (flip : L → ZMod 2) : reflectedClaim (corner base) slack flip ∈ region base :=
    hreflection slack ht flip
  have hinput (flip : L → ZMod 2) :
      polynomialInputValue chart (Sum.elim (reflectedPowerSlack weight flip t) base) =
        claimInput base (reflectedClaim (corner base) slack flip) :=
    (hchart _ _).trans (congrArg (claimInput base)
      (reflectedClaim_eq_add_reflectedPowerSlack (corner base) weight flip t).symm)
  have haccept : tree.accepts .empty (claimInput base (reflectedClaim (corner base) slack 0)) :=
    hruns base hb _ (hinRegion 0)
      ((reflectedClaim_in_orthant_iff (corner base) slack 0 (fun j => (ht j).1)).mpr rfl)
  obtain ⟨path, hpath, hreal⟩ :=
    (tree.accepts_iff_exists_path .empty (claimInput base (reflectedClaim (corner base) slack 0)) []).mp
      ⟨haccept, by simp⟩
  have hr := rationalProgram_of_mem_rationalTree_path tree hrational .empty trivial [] path hpath
  let chosen : ↥eligible := ⟨path, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hpath,
    ⟨Sum.elim (reflectedPowerSlack weight 0 t) base, (hinput 0).symm ▸ hreal.1⟩⟩⟩
  let testIndex (i : Fin path.tests.length) : C := ⟨chosen, .inl (.inr i)⟩
  let exp (i : Fin path.tests.length) := integerLeadingExponentRow (p (testIndex i))
    (β (testIndex i)) (γ (testIndex i))
  have hRegAt (u : ℝ) (flip : L → ZMod 2) (hd : ∀ i : Fin path.registers,
      MvPolynomial.eval (reflectedPowerSlack weight flip u) (q ⟨chosen, .inl (.inl i)⟩) ≠ 0) :
      path.program.StandardRegularAt (polynomialInputValue chart (Sum.elim (reflectedPowerSlack weight flip u) base)) := by
    apply standardRegularAt_of_rationalRegister_den_ne_zero chart path.program _ hr
    intro i
    simpa only [q, family, Sum.elim_inl, rationalPathFraction, eval_specializeOperandPolynomial] using hd i
  have hReg (flip : L → ZMod 2) := hRegAt t flip (fun i => (hfrac ⟨chosen, .inl (.inl i)⟩ flip).1)
  have hTestAt (u : ℝ) (flip : L → ZMod 2) (i : Fin path.tests.length)
      (hvalid : path.program.StandardRegularAt
        (polynomialInputValue chart (Sum.elim (reflectedPowerSlack weight flip u) base))) :
      reflectedFractionValue (p (testIndex i)) (q (testIndex i)) weight flip u =
        (path.tests.get i).difference
          (path.program.eval (polynomialInputValue chart (Sum.elim (reflectedPowerSlack weight flip u) base))) := by
    have hrep := rationalPathTest_represents chart path _ hr hvalid i
    have hvalue := (div_eq_iff (isUnit_iff_ne_zero.mp hrep.1)).mpr hrep.2.symm
    simpa only [reflectedFractionValue, p, q, family, testIndex, Sum.elim_inl, rationalPathFraction,
      eval_specializeOperandPolynomial] using hvalue
  have hTestEval (i : Fin path.tests.length) (flip : L → ZMod 2) :
      reflectedFractionValue (p (testIndex i)) (q (testIndex i)) weight flip t =
        (path.tests.get i).difference
          (path.program.eval (claimInput base (reflectedClaim (corner base) slack flip))) := by
    simpa only [hinput flip] using hTestAt t flip i (hReg flip)
  have hSign (flip : L → ZMod 2) (i : Fin path.tests.length)
      (hk : (∑ j, (exp i j : ZMod 2) * flip j) = 0) :
      (path.tests.get i).sign.holds ((path.tests.get i).difference
        (path.program.eval (claimInput base (reflectedClaim (corner base) slack flip)))) := by
    have he := (hfrac (testIndex i) flip).2.2.1 hk
    rw [hTestEval i flip, hTestEval i 0] at he
    exact (pathSign_holds_iff_of_sign_eq _ he).mpr (hreal.2 _ (List.get_mem _ _))
  have hKernel : ∀ flip : L → ZMod 2, (∀ i, ∑ j, (exp i j : ZMod 2) * flip j = 0) → flip = 0 := by
    intro flip hk
    have hr' : path.realized (claimInput base (reflectedClaim (corner base) slack flip)) := by
      refine ⟨hinput flip ▸ hReg flip,?_⟩
      intro t ht
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
      exact hSign flip i (hk i)
    have iff0 := fun b => reflectedClaim_in_orthant_iff (corner base) slack b (fun j => (ht j).1)
    apply (iff0 flip).mp
    refine hsep base hb _ (hinRegion 0) _ (hinRegion flip) path hpath hreal hr' ?_ ((iff0 0).mpr rfl)
    intro i c hc hci
    let u : C := ⟨chosen,.inr (i,⟨c,hc⟩)⟩
    have eq (b : L → ZMod 2) : reflectedFractionValue (p u) (q u) weight b t =
        path.program.eval (claimInput base (reflectedClaim (corner base) slack b)) i - c := by
      rw [← hinput b]
      have hrep := rationalRegister_represents chart path.program _ hr (hReg b) i
      simp only [reflectedFractionValue,p,q,u,family,Sum.elim_inr,eval_specializeOperandPolynomial,
        map_sub,map_mul,MvPolynomial.eval_C]
      apply (div_eq_iff (isUnit_iff_ne_zero.mp hrep.1)).mpr
      rw [sub_mul,hrep.2]
    have hcf := (hfrac u flip).2.1.trans (hfrac u 0).2.1.symm
    rw [eq,eq,hci,sub_self] at hcf
    exact sub_eq_zero.mp (not_ne_iff.mp fun hx => (hcf.mp hx) rfl)
  have inactive (i : Fin path.tests.length) (hi : ¬ p (testIndex i) ≠ 0) : exp i = 0 := by
    simp only [exp, integerLeadingExponentRow, if_pos (not_ne_iff.mp hi)]
  obtain ⟨selected, _, hdet⟩ := exists_active_nonsingular_exponent_rows exp
    (fun i => p (testIndex i) ≠ 0) inactive hKernel
  let select : L ↪ Fin path.tests.length :=
    ⟨fun i => (selected i).val, fun _ _ h => selected.injective (Subtype.ext h)⟩
  let leadN (i : L) := β (testIndex (select i))
  let leadD (i : L) := γ (testIndex (select i))
  have hSelectN (i : L) := hnum (testIndex (select i)) (hnumOriginal _ (selected i).property)
  have hSelectD (i : L) := hdenLead (testIndex (select i))
  have hdet_eq : Matrix.of (fun i j => (exp (selected i).val j : ℝ)) =
      Matrix.of (fun i j => (leadN i j : ℝ) - (leadD i j : ℝ)) := by
    funext i j
    simp only [exp, leadN, leadD, select, Matrix.of_apply, integerLeadingExponentRow,
      if_neg (selected i).property, Int.cast_sub, Int.cast_natCast]
    rfl
  have hTailReg : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ flip : L → ZMod 2,
      path.program.StandardRegularAt (polynomialInputValue chart (Sum.elim (reflectedPowerSlack weight flip u) base)) :=
    hfractions.mono fun u hu flip => hRegAt u flip (fun i => (hu ⟨chosen, .inl (.inl i)⟩ flip).1)
  have hTailReal : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      path.realized (polynomialInputValue chart (Sum.elim (unsignedPowerSlack weight u) base)) := by
    filter_upwards [hfractions, hTailReg] with u hu hRegU
    rw [← reflectedPowerSlack_zero]
    refine ⟨hRegU 0, ?_⟩
    intro test hmem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hmem
    have he := ((hu (testIndex i) 0).2.2.2).trans ((hfrac (testIndex i) 0).2.2.2).symm
    rw [hTestAt u 0 i (hRegU 0), hTestEval i 0] at he
    exact (pathSign_holds_iff_of_sign_eq _ he).mpr (hreal.2 _ (List.get_mem _ _))
  have hTailNonzero : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ i,
      operandSlackPathTestValue chart path (select i) weight (base, u) ≠ 0 := by
    filter_upwards [hfractions, hTailReg] with u hu hRegU
    intro i
    have hne := (hu (testIndex (select i)) 0).2.1.mpr (selected i).property
    rw [hTestAt u 0 (select i) (hRegU 0), reflectedPowerSlack_zero] at hne
    exact hne
  exact ⟨{
    base := base
    base_mem := hb
    path := path
    path_mem := hpath
    rational := hr
    weight := weight
    weight_pos := hpos
    select := select
    leadN := leadN
    leadD := leadD
    numerator_leading := fun i => (hSelectN i).1
    denominator_leading := fun i => (hSelectD i).1
    numerator_coefficient_ne_zero := fun i => (hSelectN i).2
    denominator_coefficient_ne_zero := fun i => (hSelectD i).2
    exponent_det_ne_zero := hdet_eq ▸ hdet
    regular_on_tail := hTailReg
    realized_on_tail := hTailReal
    selected_nonzero_on_tail := hTailNonzero }⟩

theorem translatedOrthant_exists_operandPathTail [DecidableEq L]
    (tree : ArithmeticDecisionTree X 0) (hrational : IsRationalDecisionTree tree)
    (chart : X → MvPolynomial (L ⊕ A) ℝ) (corner : (A → ℝ) → L → ℝ)
    (claimInput : (A → ℝ) → (L → ℝ) → X → ℝ) (region : (A → ℝ) → Set (L → ℝ))
    (hchart : ∀ x s, polynomialInputValue chart (Sum.elim s x) = claimInput x (corner x + s))
    {U : Set (A → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hregion : ∀ x ∈ U, IsOpen (region x) ∧ corner x ∈ region x)
    (hcorrect : ∀ x ∈ U, ∀ z ∈ region x, tree.accepts .empty (claimInput x z) ↔ ∀ j, corner x j ≤ z j) :
    Nonempty (OperandOrthantPathTail tree chart U) := by
  refine translatedOrthant_register_tail tree hrational chart corner claimInput region hchart hU hne
    hregion ∅ (fun x hx z hz => (hcorrect x hx z hz).mpr) ?_
  intro x hx z hz v hv P hP _ hr _ _
  exact (hcorrect x hx _ hv).mp (((tree.accepts_iff_exists_path .empty _ []).mpr ⟨P,hP,hr⟩).1)

namespace OperandOrthantPathTail

variable [DecidableEq L] {tree : ArithmeticDecisionTree X 0}
  {chart : X → MvPolynomial (L ⊕ A) ℝ} {U : Set (A → ℝ)}

theorem comparisonCount_le (tail : OperandOrthantPathTail tree chart U) :
    Fintype.card L ≤ tail.path.tests.length := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective tail.select tail.select.injective

theorem regular_positive_on_tail (tail : OperandOrthantPathTail tree chart U) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), tail.path.program.StandardRegularAt
      (polynomialInputValue chart (Sum.elim (unsignedPowerSlack tail.weight t) tail.base)) :=
  tail.regular_on_tail.mono fun t ht => by simpa only [reflectedPowerSlack_zero] using ht 0

def test (tail : OperandOrthantPathTail tree chart U) (i : L) (u : (A → ℝ) × (L → ℝ)) : ℝ :=
  rationalPathTestValue chart tail.path (tail.select i) (Sum.elim u.2 u.1)

def exponentMatrix (tail : OperandOrthantPathTail tree chart U) : Matrix L L ℝ :=
  fun i j => (tail.leadN i j : ℝ) - (tail.leadD i j : ℝ)

def slackJacobian (tail : OperandOrthantPathTail tree chart U) (t : ℝ) : Matrix L L ℝ :=
  fun i j => slackLogDerivative (fun s => tail.test i (tail.base, s)) j (unsignedPowerSlack tail.weight t)

private theorem slackLogDerivative_eq_of_eventuallyEq {f g : (L → ℝ) → ℝ} {s : L → ℝ}
    (h : f =ᶠ[𝓝 s] g) (j : L) : slackLogDerivative f j s = slackLogDerivative g j s := by
  have hline : Tendsto (Function.update s j) (𝓝 (s j)) (𝓝 s) := by
    simpa only [Function.update_eq_self] using (hasDerivAt_update s j (s j)).continuousAt.tendsto
  have hlocal : (fun u => f (Function.update s j u)) =ᶠ[𝓝 (s j)] fun u => g (Function.update s j u) :=
    hline.eventually h
  rw [slackLogDerivative, slackLogDerivative, hlocal.deriv_eq, h.self_of_nhds]

/-- The actual tests selected at the generic base have the logarithmic
Jacobian predicted by their full-chart leading terms. -/
theorem tendsto_slackJacobian [Fintype X] (tail : OperandOrthantPathTail tree chart U) :
    Tendsto tail.slackJacobian (𝓝[>] (0 : ℝ)) (𝓝 tail.exponentMatrix) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  let full := rationalPathTest chart tail.path (tail.select i)
  let p := specializeOperandPolynomial (operandCoefficientPolynomial full.num) tail.base
  let q := specializeOperandPolynomial (operandCoefficientPolynomial full.den) tail.base
  have hN : IsLeadingSlackMonomial p tail.weight (tail.leadN i) :=
    leadingSlackMonomial_specialize _ _ _ (tail.numerator_leading i) _ (tail.numerator_coefficient_ne_zero i)
  have hD : IsLeadingSlackMonomial q tail.weight (tail.leadD i) :=
    leadingSlackMonomial_specialize _ _ _ (tail.denominator_leading i) _ (tail.denominator_coefficient_ne_zero i)
  apply Tendsto.congr' _ (tendsto_slackLogDerivative_fraction p q tail.weight (tail.leadN i) (tail.leadD i) hN hD j)
  filter_upwards [tail.regular_positive_on_tail] with t ht
  let s := unsignedPowerSlack tail.weight t
  let join (y : L → ℝ) := Sum.elim y tail.base
  have hjoin : Continuous join := by
    apply continuous_pi
    intro k
    rcases k with k | k
    · exact continuous_apply k
    · exact continuous_const
  have hloc := (hjoin.continuousAt (x := s)).tendsto.eventually
    (rationalPathTestValue_eventually_eq_fraction chart tail.path (tail.select i) (join s) tail.rational ht)
  have heq : (fun y => tail.test i (tail.base, y)) =ᶠ[𝓝 s] fractionSlackValue p q := by
    filter_upwards [hloc] with y hy
    simpa only [test, fractionSlackValue, Function.comp_def, p, q, full, join,
      eval_specializeOperandPolynomial] using! hy
  exact (slackLogDerivative_eq_of_eventuallyEq heq j).symm

theorem eventually_jacobian_det_ne_zero_and_tendsto_inv [Fintype X] (tail : OperandOrthantPathTail tree chart U) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), (tail.slackJacobian t).det ≠ 0) ∧
      Tendsto (fun t => (tail.slackJacobian t)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 (tail.exponentMatrix⁻¹)) :=
  MatrixComplexity.BatchedTop1.eventually_jacobian_det_ne_zero_and_tendsto_inv
    tail.tendsto_slackJacobian tail.exponent_det_ne_zero

theorem tendsto_fixedSlackMixedCoefficients [Fintype X] (tail : OperandOrthantPathTail tree chart U)
    {I J : Type*} (left : I → A → ℝ) (right : J → A → ℝ) :
    Tendsto (fun t k i j => fixedSlackMixedDerivative
      (normalizeAtOperands (operandSlackPathTestValue chart tail.path (tail.select k) tail.weight) tail.base)
      (left i) (right j) (tail.base, t)) (𝓝[>] (0 : ℝ))
      (𝓝 (fun k i j => fixedSlackMixedDerivative (normalizedOperandSlackFraction
        (operandCoefficientPolynomial (rationalPathTest chart tail.path (tail.select k)).num)
        (operandCoefficientPolynomial (rationalPathTest chart tail.path (tail.select k)).den)
        tail.weight (tail.leadN k) (tail.leadD k) tail.base) (left i) (right j) (tail.base, 0))) :=
  tendsto_normalized_operandSlackPathTest_coefficients chart tail.path tail.select tail.weight tail.leadN tail.leadD
    tail.rational tail.base left right tail.numerator_leading tail.denominator_leading
    tail.numerator_coefficient_ne_zero tail.denominator_coefficient_ne_zero tail.regular_positive_on_tail

theorem contDiffAt_test [Fintype X] {order : ℕ∞ω} (tail : OperandOrthantPathTail tree chart U) (i : L)
    (u : (A → ℝ) × (L → ℝ))
    (hregular : tail.path.program.StandardRegularAt (polynomialInputValue chart (Sum.elim u.2 u.1))) :
    ContDiffAt ℝ order (tail.test i) u := by
  let coords : L ⊕ A → ((A → ℝ) × (L → ℝ)) →L[ℝ] ℝ := fun k =>
    match k with
    | .inl j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ (A → ℝ) (L → ℝ))
    | .inr a => (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.fst ℝ (A → ℝ) (L → ℝ))
  let input (w : (A → ℝ) × (L → ℝ)) := polynomialInputValue chart (Sum.elim w.2 w.1)
  have hcoords (w : (A → ℝ) × (L → ℝ)) : (fun k => coords k w) = Sum.elim w.2 w.1 := by
    funext k
    cases k <;> rfl
  have hinput : ContDiff ℝ order input := by
    apply contDiff_pi.mpr
    intro x
    refine contDiff_iff_contDiffAt.mpr fun w => ?_
    have ha := (AnalyticOnNhd.eval_continuousLinearMap' coords (chart x)) w (Set.mem_univ _)
    simpa only [hcoords, input, polynomialInputValue] using (ha.contDiffAt (n := order))
  let selected := tail.path.tests.get (tail.select i)
  have hleft := tail.path.program.contDiffAt_eval (order := order) (input u) hregular selected.left
  have hright := tail.path.program.contDiffAt_eval (order := order) (input u) hregular selected.right
  exact (hleft.sub hright).comp u hinput.contDiffAt

end OperandOrthantPathTail

end MatrixComplexity.BatchedTop1
