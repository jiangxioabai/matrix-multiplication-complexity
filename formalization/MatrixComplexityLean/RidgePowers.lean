import MatrixComplexityLean.RidgeZariski
import MatrixComplexityLean.CoefficientBorderTensorProducts

/-! # Interpolation from complex Zariski border rank by separating a finite span -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

private theorem coefficientRankAtMost_weightedSum {ι : Type} [Fintype ι]
    (f : ι → I × (J × L) → ℂ) (w : ι → ℂ) {r : ℕ}
    (h : ∀ i, CoefficientRankAtMost (f i) r) :
    CoefficientRankAtMost (fun t => ∑ i, w i * f i t) (Fintype.card ι * r) := by
  classical
  simp only [CoefficientRankAtMost] at h
  choose α terms left right output hcard hf using h
  refine ⟨Σ i, α i, Finset.univ.sigma terms,
    fun u x => w u.1 * left u.1 u.2 x,
    fun u y => right u.1 u.2 y,
    fun u z => output u.1 u.2 z, ?_, ?_⟩
  · rw [Finset.card_sigma]
    calc
      (∑ i, (terms i).card) ≤ ∑ _ : ι, r :=
        Finset.sum_le_sum (fun i _ => hcard i)
      _ = Fintype.card ι * r := by simp
  · intro t
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [hf i t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp only [mul_assoc]

private noncomputable def coordinateCounts {σ : Type*} [Fintype σ] {d : ℕ}
    (f : Fin d → σ) (j : σ) : Fin (d + 1) := by
  classical
  exact ⟨Fintype.card {i // f i = j}, Nat.lt_succ_of_le (by
    simpa using Fintype.card_subtype_le (fun i => f i = j))⟩

private theorem prod_byCoordinateCounts {σ : Type*} [Fintype σ] {d : ℕ}
    (U : σ → ℂ) (f : Fin d → σ) :
    (∏ j, U j ^ (coordinateCounts f j).val) = ∏ i, U (f i) := by
  classical
  simpa only [coordinateCounts, Finset.prod_const, Finset.card_univ] using Fintype.prod_fiberwise' f U

theorem complex_power [Fintype I] [Fintype J] [Fintype L]
    {T : I × (J × L) → ℂ} {r : ℕ} (hT : Border T r) (d : ℕ) :
    CoefficientRankAtMost (coefficientTensorPower T d)
      ((d + 1) ^ Fintype.card (I × (J × L)) * r ^ d) := by
  classical
  let σ := I × (J × L)
  let Count := σ → Fin (d + 1)
  let S : Set (σ → ℂ) := {M | CoefficientRankAtMost M r}
  let features (U : σ → ℂ) (e : Count) := ∏ j, U j ^ (e j).val
  let W : Submodule ℂ (Count → ℂ) := Submodule.span ℂ (features '' S)
  have hmem : features T ∈ W := by
    by_contra hn
    obtain ⟨l,hl,ht⟩ := LinearMap.exists_extend_of_notMem (0 : W →ₗ[ℂ] ℂ) hn 1
    let e₀ : Count → Count → ℂ := fun i : Count => Pi.single i (1:ℂ)
    let p : MvPolynomial σ ℂ := ∑ i : Count, MvPolynomial.C (l (e₀ i)) *
      ∏ j, (MvPolynomial.X j) ^ (i j).val
    have he (U : σ → ℂ) : MvPolynomial.eval U p = l (features U) := by
      have ha : features U = ∑ i : Count, features U i • e₀ i := by
        funext i
        rw [Finset.sum_apply,Finset.sum_eq_single i]
        · simp [e₀]
        · intro j _ hn; simp [e₀,Pi.single_apply,Ne.symm hn]
        · simp
      rw [ha]
      simp [p,features,map_sum,map_prod,mul_comm]
    have hh := hT p (fun U hu => by
      rw [he]
      exact DFunLike.congr_fun hl ⟨features U,Submodule.subset_span (mem_image_of_mem features hu)⟩)
    rw [he,ht] at hh
    exact one_ne_zero hh
  obtain ⟨v, hv, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (features '' S)
  have hspanMem : features T ∈ Submodule.span ℂ (Set.range v) := by
    rw [hspan]
    exact hmem
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hspanMem
  change ∀ i, ∃ U, U ∈ S ∧ features U = v i at hv
  choose U hU hUv using hv
  have heq : (fun t => ∑ i, w i * coefficientTensorPower (U i) d t) =
      coefficientTensorPower T d := by
    funext t
    let counts : Count := coordinateCounts (fun i => (t.1 i, t.2.1 i, t.2.2 i))
    have hread (Z : σ → ℂ) : features Z counts = coefficientTensorPower Z d t :=
      prod_byCoordinateCounts Z _
    simp only [← hread, hUv]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hw counts
  have hsum := coefficientRankAtMost_weightedSum (fun i => coefficientTensorPower (U i) d) w
    (fun i => (hU i : CoefficientRankAtMost (U i) r).tensorPower d)
  rw [heq] at hsum
  rcases hsum with ⟨α, terms, a, b, c, hcard, h⟩
  have hdim : Module.finrank ℂ W ≤ (d + 1) ^ Fintype.card σ := by
    calc
      Module.finrank ℂ W ≤ Module.finrank ℂ (Count → ℂ) := Submodule.finrank_le W
      _ = _ := by simp only [Count, Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin]
  refine ⟨α, terms, a, b, c, hcard.trans ?_, h⟩
  simpa only [Fintype.card_fin] using Nat.mul_le_mul_right (r ^ d) hdim

end MatrixComplexity.RidgePrediction
