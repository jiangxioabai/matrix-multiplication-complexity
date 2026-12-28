import MatrixComplexityLean.TopOneSide

/-! # Charging the jet decomposition only at mixed gates

The induction follows the shared proof in VerificationAnalyticRank,
with a separate zero-cost case for one-sided registers.
-/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open MatrixProductVerification.AnalyticRank BilinearAlgorithms
variable {I J L X : Type} [Fintype X] [Fintype I] [Fintype J]

private abbrev Slopes (I J : Type*) := (I → ℝ) × (J → ℝ)

private def rankSpan (S : Finset (Slopes I J)) : Submodule ℝ (I → J → ℝ) :=
  Submodule.span ℝ ((fun x : Slopes I J => product x.1 x.2) '' (S : Set _))

private theorem rankSpan_mono {S T : Finset (Slopes I J)} (h : S ⊆ T) : rankSpan S ≤ rankSpan T :=
  Submodule.span_mono (Set.image_mono h)

private theorem product_mem_rankSpan {S : Finset (Slopes I J)} {x : Slopes I J}
    (hx : x ∈ S) : product x.1 x.2 ∈ rankSpan S :=
  Submodule.subset_span (Set.mem_image_of_mem _ hx)

private theorem exists_common_factors (side : X → Bool) {n : ℕ} (P : Program X n) (base : X → ℝ)
    (l : X → I → ℝ) (r : X → J → ℝ) (hp : P.StandardRegularAt base)
    (hl : ∀ a, side a = false → ∀ i, l a i = 0)
    (hr : ∀ a, side a = true → ∀ j, r a j = 0) :
    ∃ S : Finset (Slopes I J), S.card ≤ 2 * mixedCount side P ∧
      ∀ g, (P.evalJet base l r g).mixed ∈ rankSpan S := by
  classical
  induction P with
  | empty => exact ⟨∅, by simp [mixedCount], fun g => Fin.elim0 g⟩
  | push prev gate ih =>
    obtain ⟨S, hcard, hprev⟩ := ih hp.1
    have keep {gate : Gate X _} {T : Finset (Slopes I J)}
        (hST : S ⊆ T) (hT : T.card ≤ 2 * mixedCount side (Program.push prev gate))
        (hnew : ((Program.push prev gate).evalJet base l r 0).mixed ∈ rankSpan T) :
        ∃ U : Finset (Slopes I J), U.card ≤ 2 * mixedCount side (Program.push prev gate) ∧
          ∀ g, ((Program.push prev gate).evalJet base l r g).mixed ∈ rankSpan U :=
      ⟨T, hT, fun g => Fin.cases hnew (fun h => rankSpan_mono hST (hprev h)) g⟩
    by_cases he : Unilateral side (prev.push gate) 0
    · refine keep (T := S) (fun _ h => h) ?_ ?_
      · simp only [mixedCount]
        omega
      · rw [mixed_zero side _ _ he _ hp _ _ hl hr]
        exact (rankSpan S).zero_mem
    have hgate : mixedFee side prev gate = gate.nonlinearCost := if_neg he
    cases gate with
    | constant c =>
      exact keep (gate := .constant c) (T := S) (fun _ h => h) (by simp only [mixedCount]; omega) (rankSpan S).zero_mem
    | input x =>
      exact keep (gate := .input x) (T := S) (fun _ h => h) (by simp only [mixedCount]; omega) (rankSpan S).zero_mem
    | add a b =>
      exact keep (gate := .add a b) (T := S) (fun _ h => h) (by simp only [mixedCount]; omega)
        ((rankSpan S).add_mem (hprev a) (hprev b))
    | sub a b =>
      exact keep (gate := .sub a b) (T := S) (fun _ h => h) (by simp only [mixedCount]; omega)
        ((rankSpan S).sub_mem (hprev a) (hprev b))
    | unary op g =>
      let a := prev.evalJet base l r g
      let x : Slopes I J := (a.left, op.second a.value • a.right)
      let T := insert x S
      have hST : S ⊆ T := Finset.subset_insert _ _
      refine keep (gate := .unary op g) (T := T) hST ?_ ?_
      · have h := Finset.card_insert_le x S
        simp only [T,mixedCount,hgate,Gate.nonlinearCost]
        omega
      · exact (rankSpan T).add_mem ((rankSpan T).smul_mem _ (rankSpan_mono hST (hprev g)))
          (product_mem_rankSpan (x := x) (Finset.mem_insert_self _ _))
    | binary op g h =>
      let a := prev.evalJet base l r g
      let b := prev.evalJet base l r h
      let x : Slopes I J := (a.left, Jet.binaryRowLeft op a b)
      let y : Slopes I J := (b.left, Jet.binaryRowRight op a b)
      let T := insert x (insert y S)
      have hST : S ⊆ T := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
      refine keep (gate := .binary op g h) (T := T) hST ?_ ?_
      · have h₁ := Finset.card_insert_le x (insert y S)
        have h₂ := Finset.card_insert_le y S
        simp only [T,mixedCount,hgate,Gate.nonlinearCost]
        omega
      · exact (rankSpan T).add_mem
          ((rankSpan T).add_mem ((rankSpan T).smul_mem _ (rankSpan_mono hST (hprev g)))
            ((rankSpan T).smul_mem _ (rankSpan_mono hST (hprev h))))
          ((rankSpan T).add_mem (product_mem_rankSpan (x := x) (Finset.mem_insert_self _ _))
            (product_mem_rankSpan (x := y) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))

/-- Rank accounting for the syntactic mixed coefficients of all outputs.
Free unilateral gates add no factors. -/
theorem rank_mixed_only (side : X → Bool) {n : ℕ} (P : Program X n)
    (base : X → ℝ) (l : X → I → ℝ) (r : X → J → ℝ) (out : L → Fin n)
    (hp : P.StandardRegularAt base)
    (hl : ∀ a, side a = false → ∀ i, l a i = 0)
    (hr : ∀ a, side a = true → ∀ j, r a j = 0) :
    CoefficientRankAtMost
      (fun e : I × (J × L) => (P.evalJet base l r (out e.2.2)).mixed e.1 e.2.1)
      (2 * mixedCount side P) := by
  classical
  obtain ⟨S, hcard, hrankSpan⟩ := exists_common_factors side P base l r hp hl hr
  let e := (Finset.equivFin S).symm
  let z (t : Fin S.card) : Slopes I J := (e t).val
  have hz : Set.range (fun t => product (z t).1 (z t).2) =
      (fun w : Slopes I J => product w.1 w.2) '' (S : Set _) := by
    ext f
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨z t, (e t).2, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨t, ht⟩ := e.surjective (⟨w, hw⟩ : S)
      exact ⟨t, by simp [z, ht]⟩
  have hex (o : L) : ∃ c : Fin S.card → ℝ,
      ∑ t, c t • product (z t).1 (z t).2 = (P.evalJet base l r (out o)).mixed := by
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    rw [hz]
    exact hrankSpan (out o)
  choose c hc using hex
  refine ⟨Fin S.card, Finset.univ, fun t => (z t).1, fun t => (z t).2,
    fun t o => c o t, ?_, ?_⟩
  · simpa using hcard
  · rintro ⟨i, j, o⟩
    have hij := (congrFun (congrFun (hc o) i) j).symm
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, product, mul_comm] using hij

end MatrixComplexity.BatchedTop1
