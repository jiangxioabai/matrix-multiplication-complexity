import MatrixComplexityLean.BatchedTop1RationalPaths

/-!
# The comparison lower bound for rational orthant decision trees

A finite family contains the register and test fractions of every accepting
path that has a regular execution on the polynomial slack chart. Common
weights and a sufficiently small positive parameter let the actual tree
select a path. The unreflected signs preserve that path on the entire
positive-side tail. The reflected signs force a comparison for each
independent slack coordinate.
-/

noncomputable section

namespace MatrixComplexity.BatchedTop1

open Filter Set SignType MatrixProductVerification MatrixProductVerification.AnalyticRank
open scoped BigOperators Topology

private theorem eventually_small_positive_slacks {L : Type*} [Fintype L] (weight : L → ℕ)
    (hweight : ∀ j, 0 < weight j) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, 0 < t ^ weight j ∧ t ^ weight j < δ := by
  apply eventually_all.mpr
  intro j
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hc : ContinuousAt (fun t : ℝ => t ^ weight j) 0 := (continuous_id.pow _).continuousAt
  have ht : Tendsto (fun t : ℝ => t ^ weight j) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ weight j)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [zero_pow (hweight j).ne'] at ht
  have hsmall := Filter.Tendsto.eventually_lt_const hδ ht
  exact (hp.and hsmall).mono fun t h => ⟨pow_pos h.1 _, h.2⟩

/-- One accepting path, selected using the same weights and leading
monomials as the finite reflected fraction family. -/
structure RationalOrthantPathTail {X L : Type*} [Fintype L]
    (tree : ArithmeticDecisionTree X 0) (chart : X → MvPolynomial L ℝ)
    (claimInput : (L → ℝ) → X → ℝ) (U : Set (L → ℝ)) where
  path : ArithmeticPath X
  claim : L → ℝ
  path_mem : path ∈ tree.paths .empty []
  claim_mem : claim ∈ U
  claim_realized : path.realized (claimInput claim)
  comparisons : Fintype.card L ≤ path.tests.length ∧ path.tests.length ≤ tree.comparisonBound
  rational : IsRationalProgram path.program
  weight : L → ℕ
  weight_pos : ∀ j, 0 < weight j
  leadN : Fin path.tests.length → L →₀ ℕ
  leadD : Fin path.tests.length → L →₀ ℕ
  numerator_leading : ∀ i, (rationalPathTest chart path i).num ≠ 0 →
    IsLeadingSlackMonomial (rationalPathTest chart path i).num weight (leadN i)
  denominator_leading : ∀ i, IsLeadingSlackMonomial (rationalPathTest chart path i).den weight (leadD i)
  regular_on_tail : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ flip : L → ZMod 2,
    path.program.StandardRegularAt (polynomialInputValue chart (reflectedPowerSlack weight flip t))
  realized_on_tail : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    path.realized (polynomialInputValue chart (reflectedPowerSlack weight 0 t))

/-- A rational tree deciding a translated orthant selects a single actual
accepting execution for all sufficiently small points on its positive
slack curve. Its test fractions retain their leading monomials. -/
theorem translatedOrthant_rational_path_on_tail {X L : Type*} [Fintype L]
    (tree : ArithmeticDecisionTree X 0) (hrational : IsRationalDecisionTree tree)
    (corner : L → ℝ) (claimInput : (L → ℝ) → X → ℝ) (chart : X → MvPolynomial L ℝ)
    (hchart : ∀ s, polynomialInputValue chart s = claimInput (corner + s))
    {U : Set (L → ℝ)} (hU : IsOpen U) (hcorner : corner ∈ U)
    (hcorrect : ∀ z ∈ U, tree.accepts .empty (claimInput z) ↔ ∀ j, corner j ≤ z j) :
    Nonempty (RationalOrthantPathTail tree chart claimInput U) := by
  classical
  let canRun (path : ArithmeticPath X) :=
    ∃ s : L → ℝ, path.program.StandardRegularAt (polynomialInputValue chart s)
  let eligible := (tree.paths .empty []).toFinset.filter canRun
  let FractionIndex := Σ path : ↥eligible, RationalPathIndex path.val
  letI : Fintype FractionIndex := by
    dsimp [FractionIndex]
    infer_instance
  let family (i : FractionIndex) : SlackFraction L := rationalPathFraction chart i.1.val i.2
  have hden (i : FractionIndex) : (family i).den ≠ 0 := by
    have hi : i.1.val ∈ (tree.paths .empty []).toFinset.filter canRun := i.1.property
    obtain ⟨hmem, ⟨s, hs⟩⟩ := Finset.mem_filter.mp hi
    have hr := rationalProgram_of_mem_rationalTree_path tree hrational .empty trivial []
      i.1.val (List.mem_toFinset.mp hmem)
    exact rationalPathFraction_den_ne_zero chart i.1.val s hr hs i.2
  obtain ⟨weight, rows, leadN, leadD, hweight, hLeadN, hLeadD, _, hfractions⟩ :=
    exists_finite_rationalLeadingReflections (fun i => (family i).num) (fun i => (family i).den) hden
  obtain ⟨δ, hδ, hreflection⟩ := exists_reflectedClaim_mem_of_isOpen corner hU hcorner
  obtain ⟨t, hfrac, ht⟩ := (hfractions.and (eventually_small_positive_slacks weight hweight δ hδ)).exists
  let slack (j : L) := t ^ weight j
  have hregion (flip : L → ZMod 2) : reflectedClaim corner slack flip ∈ U := hreflection slack ht flip
  have hinput (flip : L → ZMod 2) :
      polynomialInputValue chart (reflectedPowerSlack weight flip t) =
        claimInput (reflectedClaim corner slack flip) :=
    (hchart _).trans (congrArg claimInput (reflectedClaim_eq_add_reflectedPowerSlack corner weight flip t).symm)
  have haccept : tree.accepts .empty (claimInput (reflectedClaim corner slack 0)) :=
    (hcorrect _ (hregion 0)).mpr ((reflectedClaim_in_orthant_iff corner slack 0 (fun j => (ht j).1)).mpr rfl)
  obtain ⟨path, hpath, hreal⟩ :=
    (tree.accepts_iff_exists_path .empty (claimInput (reflectedClaim corner slack 0)) []).mp ⟨haccept, by simp⟩
  have hr := rationalProgram_of_mem_rationalTree_path tree hrational .empty trivial [] path hpath
  let chosen : ↥eligible := ⟨path, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hpath,
    ⟨reflectedPowerSlack weight 0 t, (hinput 0).symm ▸ hreal.1⟩⟩⟩
  let row (i : Fin path.tests.length) := rows ⟨chosen, .inr i⟩
  have hRegAt (u : ℝ) (flip : L → ZMod 2) (hDen : ∀ i : Fin path.registers,
      MvPolynomial.eval (reflectedPowerSlack weight flip u) (family ⟨chosen, .inl i⟩).den ≠ 0) :
      path.program.StandardRegularAt (polynomialInputValue chart (reflectedPowerSlack weight flip u)) :=
    standardRegularAt_of_rationalRegister_den_ne_zero chart path.program _ hr
      hDen
  have hReg (flip : L → ZMod 2) :
      path.program.StandardRegularAt (polynomialInputValue chart (reflectedPowerSlack weight flip t)) :=
    hRegAt t flip (fun i => (hfrac ⟨chosen, .inl i⟩ flip).1)
  have hTestAt (u : ℝ) (flip : L → ZMod 2) (i : Fin path.tests.length)
      (hvalid : path.program.StandardRegularAt (polynomialInputValue chart (reflectedPowerSlack weight flip u))) :
      reflectedFractionValue (family ⟨chosen, .inr i⟩).num (family ⟨chosen, .inr i⟩).den weight flip u =
        (path.tests.get i).difference
          (path.program.eval (polynomialInputValue chart (reflectedPowerSlack weight flip u))) := by
    have hrep := rationalPathTest_represents chart path _ hr hvalid i
    exact (div_eq_iff (isUnit_iff_ne_zero.mp hrep.1)).mpr hrep.2.symm
  have hTestEval (flip : L → ZMod 2) (i : Fin path.tests.length) :
      reflectedFractionValue (family ⟨chosen, .inr i⟩).num (family ⟨chosen, .inr i⟩).den weight flip t =
        (path.tests.get i).difference (path.program.eval (claimInput (reflectedClaim corner slack flip))) := by
    simpa only [hinput flip] using hTestAt t flip i (hReg flip)
  have hsign (flip : L → ZMod 2) (i : Fin path.tests.length) (hk : (∑ j, row i j * flip j) = 0) :
      (path.tests.get i).sign.holds ((path.tests.get i).difference
        (path.program.eval (claimInput (reflectedClaim corner slack flip)))) := by
    have hEq := (hfrac ⟨chosen, .inr i⟩ flip).2.2.1 hk
    rw [hTestEval flip i, hTestEval 0 i] at hEq
    exact (pathSign_holds_iff_of_sign_eq _ hEq).mpr (hreal.2 _ (List.get_mem _ _))
  have hcost := translatedOrthant_comparison_path_of_parities tree path hpath corner slack
    (fun j => (ht j).1) claimInput hcorrect hregion (fun flip => hinput flip ▸ hReg flip) row hsign
  have hTailReg : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ flip : L → ZMod 2,
      path.program.StandardRegularAt (polynomialInputValue chart (reflectedPowerSlack weight flip u)) :=
    hfractions.mono fun u hu flip => hRegAt u flip (fun i => (hu ⟨chosen, .inl i⟩ flip).1)
  have hTailReal : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      path.realized (polynomialInputValue chart (reflectedPowerSlack weight 0 u)) := by
    filter_upwards [hfractions, hTailReg] with u hu hRegU
    refine ⟨hRegU 0, ?_⟩
    intro test hmem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hmem
    have hEq := ((hu ⟨chosen, .inr i⟩ 0).2.2.2).trans ((hfrac ⟨chosen, .inr i⟩ 0).2.2.2).symm
    rw [hTestAt u 0 i (hRegU 0), hTestEval 0 i] at hEq
    exact (pathSign_holds_iff_of_sign_eq _ hEq).mpr (hreal.2 _ (List.get_mem _ _))
  exact ⟨{
    path := path
    claim := reflectedClaim corner slack 0
    path_mem := hpath
    claim_mem := hregion 0
    claim_realized := hreal
    comparisons := hcost
    rational := hr
    weight := weight
    weight_pos := hweight
    leadN := fun i => leadN ⟨chosen, .inr i⟩
    leadD := fun i => leadD ⟨chosen, .inr i⟩
    numerator_leading := fun i => hLeadN ⟨chosen, .inr i⟩
    denominator_leading := fun i => hLeadD ⟨chosen, .inr i⟩
    regular_on_tail := hTailReg
    realized_on_tail := hTailReal }⟩

/-- The comparison bound follows from the actual fixed accepting path. -/
theorem translatedOrthant_rational_comparison_path {X L : Type*} [Fintype L]
    (tree : ArithmeticDecisionTree X 0) (hrational : IsRationalDecisionTree tree)
    (corner : L → ℝ) (claimInput : (L → ℝ) → X → ℝ) (chart : X → MvPolynomial L ℝ)
    (hchart : ∀ s, polynomialInputValue chart s = claimInput (corner + s))
    {U : Set (L → ℝ)} (hU : IsOpen U) (hcorner : corner ∈ U)
    (hcorrect : ∀ z ∈ U, tree.accepts .empty (claimInput z) ↔ ∀ j, corner j ≤ z j) :
    ∃ (path : ArithmeticPath X) (claim : L → ℝ),
      path ∈ tree.paths .empty [] ∧ claim ∈ U ∧ path.realized (claimInput claim) ∧
      Fintype.card L ≤ path.tests.length ∧ path.tests.length ≤ tree.comparisonBound := by
  obtain ⟨tail⟩ := translatedOrthant_rational_path_on_tail tree hrational corner claimInput chart hchart hU hcorner hcorrect
  exact ⟨tail.path, tail.claim, tail.path_mem, tail.claim_mem, tail.claim_realized, tail.comparisons⟩

/-- For the actual padded matrix-score construction, a rational tree that
recognizes all active anchors has a comparison bound of at least `m*n`. -/
theorem paddedTop1_rational_comparison_lowerBound {m n : ℕ} (rowPad candidatePad extra : ℕ)
    (tree : ArithmeticDecisionTree (PaddedTop1Coordinate m n rowPad candidatePad extra) 0)
    (hrational : IsRationalDecisionTree tree)
    (A : Fin m → Fin n → ℝ) (B : Fin n → Fin n → ℝ)
    {U : Set (Fin m × Fin n → ℝ)} (hU : IsOpen U) (hcorner : matrixClaimCorner A B ∈ U)
    (hcorrect : ∀ z ∈ U, tree.accepts .empty (paddedTop1ClaimInput rowPad candidatePad extra A B z) ↔
      paddedAnchorPredicate rowPad candidatePad extra A B z) :
    m * n ≤ tree.comparisonBound := by
  obtain ⟨_, _, _, _, _, hpathCost, htreeCost⟩ := translatedOrthant_rational_comparison_path tree hrational
    (matrixClaimCorner A B) (paddedTop1ClaimInput rowPad candidatePad extra A B)
    (paddedTop1SlackPolynomials rowPad candidatePad extra A B)
    (polynomialInputValue_paddedTop1SlackPolynomials rowPad candidatePad extra A B) hU hcorner
    (fun z hz => (hcorrect z hz).trans (paddedAnchorPredicate_iff_orthant rowPad candidatePad extra A B z))
  simpa only [Fintype.card_prod, Fintype.card_fin] using hpathCost.trans htreeCost

end MatrixComplexity.BatchedTop1
