import MatrixComplexityLean.AlgebraicBorderRank
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid

/-!
# Products and powers of coefficient border rank

Taking a product of two coefficient tensors multiplies the number of rank-one terms in their
decompositions. The product and power maps are continuous in the coefficient topology,
so each bound extends to the closure of the corresponding rank loci.
-/

namespace MatrixComplexity.BilinearAlgorithms

open Set
open scoped BigOperators

variable {K : Type*} [CommSemiring K] {I J L I' J' L' : Type*}

/-- The tensor product with the two left, right, and output coordinate spaces grouped. -/
def coefficientTensorProduct (T : I × (J × L) → K) (U : I' × (J' × L') → K) :
    (I × I') × ((J × J') × (L × L')) → K :=
  fun q => T (q.1.1, q.2.1.1, q.2.2.1) * U (q.1.2, q.2.1.2, q.2.2.2)

/-- Pairing every term of the two decompositions gives a rank bound for the tensor product. -/
theorem CoefficientRankAtMost.product
    {T : I × (J × L) → K} {U : I' × (J' × L') → K} {r s : ℕ}
    (hT : CoefficientRankAtMost T r) (hU : CoefficientRankAtMost U s) :
    CoefficientRankAtMost (coefficientTensorProduct T U) (r * s) := by
  classical
  rcases hT with ⟨α, a, leftT, rightT, outT, ha, hT⟩
  rcases hU with ⟨β, b, leftU, rightU, outU, hb, hU⟩
  refine ⟨α × β, a ×ˢ b,
    fun i x => leftT i.1 x.1 * leftU i.2 x.2,
    fun i y => rightT i.1 y.1 * rightU i.2 y.2,
    fun i z => outT i.1 z.1 * outU i.2 z.2, ?_, ?_⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul ha hb
  · intro q
    rw [coefficientTensorProduct, hT, hU, Finset.sum_product, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (leftT i q.1.1 * rightT i q.2.1.1 * outT i q.2.2.1) *
        (leftU j q.1.2 * rightU j q.2.1.2 * outU j q.2.2.2) =
      (leftT i q.1.1 * leftU j q.1.2) * (rightT i q.2.1.1 * rightU j q.2.1.2) *
        (outT i q.2.2.1 * outU j q.2.2.2)
    ac_rfl

section Topology

variable [TopologicalSpace K] [ContinuousMul K]

theorem continuous_coefficientTensorProduct :
    Continuous (fun p : (I × (J × L) → K) × (I' × (J' × L') → K) =>
      coefficientTensorProduct p.1 p.2) := by
  apply continuous_pi
  intro q
  exact ((continuous_apply (q.1.1, q.2.1.1, q.2.2.1)).comp continuous_fst).mul
    ((continuous_apply (q.1.2, q.2.1.2, q.2.2.2)).comp continuous_snd)

/-- Coefficient border-rank bounds are submultiplicative in the coefficient topology. -/
theorem coefficientTensorProduct_mem_closure_rankAtMost
    {T : I × (J × L) → K} {U : I' × (J' × L') → K} {r s : ℕ}
    (hT : T ∈ closure {M | CoefficientRankAtMost M r})
    (hU : U ∈ closure {M | CoefficientRankAtMost M s}) :
    coefficientTensorProduct T U ∈ closure {M | CoefficientRankAtMost M (r * s)} := by
  let A : Set (I × (J × L) → K) := {M | CoefficientRankAtMost M r}
  let B : Set (I' × (J' × L') → K) := {M | CoefficientRankAtMost M s}
  have hmap : MapsTo (fun p => coefficientTensorProduct p.1 p.2) (A ×ˢ B)
      {M | CoefficientRankAtMost M (r * s)} :=
    fun _ hp => CoefficientRankAtMost.product hp.1 hp.2
  have hp : (T, U) ∈ closure (A ×ˢ B) := by
    rw [closure_prod_eq]
    exact ⟨hT, hU⟩
  exact hmap.closure continuous_coefficientTensorProduct hp

end Topology

/-- The tensor power with the copies of each coordinate space grouped. -/
def coefficientTensorPower (T : I × (J × L) → K) (d : ℕ) :
    (Fin d → I) × ((Fin d → J) × (Fin d → L)) → K :=
  fun q => ∏ i : Fin d, T (q.1 i, q.2.1 i, q.2.2 i)

/-- A rank decomposition of a power is indexed by choices of one term in each factor. -/
theorem CoefficientRankAtMost.tensorPower {T : I × (J × L) → K} {r : ℕ}
    (hT : CoefficientRankAtMost T r) (d : ℕ) :
    CoefficientRankAtMost (coefficientTensorPower T d) (r ^ d) := by
  classical
  rcases hT with ⟨α, terms, left, right, output, hcard, hT⟩
  refine ⟨Fin d → ↑terms, Finset.univ,
    fun f x => ∏ i, left (f i).val (x i),
    fun f y => ∏ i, right (f i).val (y i),
    fun f z => ∏ i, output (f i).val (z i), ?_, ?_⟩
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact Nat.pow_le_pow_left hcard d
  · intro q
    have hcoeff (i : Fin d) : T (q.1 i, q.2.1 i, q.2.2 i) =
        ∑ j : terms, left j.val (q.1 i) * right j.val (q.2.1 i) * output j.val (q.2.2 i) := by
      rw [hT, ← Finset.sum_attach, Finset.attach_eq_univ]
    unfold coefficientTensorPower
    simp_rw [hcoeff]
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Finset.prod_mul_distrib]

theorem continuous_coefficientTensorPower [TopologicalSpace K] [ContinuousMul K] (d : ℕ) :
    Continuous (fun T : I × (J × L) → K => coefficientTensorPower T d) :=
  continuous_pi fun q => continuous_finsetProd Finset.univ fun i _ =>
    continuous_apply (q.1 i, q.2.1 i, q.2.2 i)

theorem coefficientTensorPower_mem_closure_rankAtMost [TopologicalSpace K] [ContinuousMul K]
    {T : I × (J × L) → K} {r : ℕ} (hT : T ∈ closure {M | CoefficientRankAtMost M r}) (d : ℕ) :
    coefficientTensorPower T d ∈ closure {M | CoefficientRankAtMost M (r ^ d)} := by
  have hmap : MapsTo (fun U : I × (J × L) → K => coefficientTensorPower U d)
      {M | CoefficientRankAtMost M r} {M | CoefficientRankAtMost M (r ^ d)} :=
    fun _ hU => CoefficientRankAtMost.tensorPower hU d
  exact hmap.closure (continuous_coefficientTensorPower d) hT

/-- Over the reals, each power of a border-rank limit lies in the linear span of powers of
rank-bounded tensors. The span is closed because its ambient coefficient space is finite-dimensional. -/
theorem coefficientTensorPower_mem_span_of_mem_closure_rankAtMost [Finite I] [Finite J] [Finite L]
    {T : I × (J × L) → ℝ} {r : ℕ} (hT : T ∈ closure {M | CoefficientRankAtMost M r}) (d : ℕ) :
    coefficientTensorPower T d ∈ Submodule.span ℝ
      ((fun U => coefficientTensorPower U d) '' {M | CoefficientRankAtMost M r}) := by
  let V := (Fin d → I) × ((Fin d → J) × (Fin d → L)) → ℝ
  let S : Set (I × (J × L) → ℝ) := {M | CoefficientRankAtMost M r}
  let P (U : I × (J × L) → ℝ) : V := coefficientTensorPower U d
  let W : Submodule ℝ V := Submodule.span ℝ (P '' S)
  have hP : Continuous P := continuous_coefficientTensorPower d
  have hspan : MapsTo P S (↑W : Set V) :=
    fun U hU => Submodule.subset_span (mem_image_of_mem P hU)
  have hclosed : IsClosed (↑W : Set V) := Submodule.closed_of_finiteDimensional W
  change P T ∈ (↑W : Set V)
  rw [← hclosed.closure_eq]
  exact hspan.closure hP hT

private theorem coefficientRankAtMost_weightedSum {ι : Type} [Fintype ι]
    (f : ι → I × (J × L) → K) (w : ι → K) {r : ℕ}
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
    (U : σ → K) (f : Fin d → σ) :
    (∏ j, U j ^ (coordinateCounts f j).val) = ∏ i, U (f i) := by
  classical
  simpa only [coordinateCounts, Finset.prod_const, Finset.card_univ] using Fintype.prod_fiberwise' f U

/-- For a real tensor in the closure of the rank-`r` locus, its `d`-fold power has an exact
decomposition with at most `(d+1)^D * r^d` terms, where `D` is the original number of
coefficients. Monomial values indexed by coordinate multiplicities give the dimension bound. -/
theorem coefficientTensorPower_rankAtMost_of_mem_closure [Fintype I] [Fintype J] [Fintype L]
    {T : I × (J × L) → ℝ} {r : ℕ} (hT : T ∈ closure {M | CoefficientRankAtMost M r}) (d : ℕ) :
    CoefficientRankAtMost (coefficientTensorPower T d)
      ((d + 1) ^ Fintype.card (I × (J × L)) * r ^ d) := by
  classical
  let σ := I × (J × L)
  let Count := σ → Fin (d + 1)
  let S : Set (σ → ℝ) := {M | CoefficientRankAtMost M r}
  let features (U : σ → ℝ) (e : Count) := ∏ j, U j ^ (e j).val
  let W : Submodule ℝ (Count → ℝ) := Submodule.span ℝ (features '' S)
  have hcontinuous : Continuous features :=
    continuous_pi fun e => continuous_finsetProd Finset.univ fun j _ =>
      (continuous_apply j).pow (e j).val
  have hmaps : MapsTo features S (↑W : Set (Count → ℝ)) :=
    fun U hU => Submodule.subset_span (mem_image_of_mem features hU)
  have hclosed : IsClosed (↑W : Set (Count → ℝ)) := Submodule.closed_of_finiteDimensional W
  have hmem : features T ∈ W := by
    change features T ∈ (↑W : Set (Count → ℝ))
    rw [← hclosed.closure_eq]
    exact hmaps.closure hcontinuous hT
  obtain ⟨v, hv, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (features '' S)
  have hspanMem : features T ∈ Submodule.span ℝ (Set.range v) := by
    rw [hspan]
    exact hmem
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspanMem
  change ∀ i, ∃ U, U ∈ S ∧ features U = v i at hv
  choose U hU hUv using hv
  have heq : (fun t => ∑ i, w i * coefficientTensorPower (U i) d t) =
      coefficientTensorPower T d := by
    funext t
    let counts : Count := coordinateCounts (fun i => (t.1 i, t.2.1 i, t.2.2 i))
    have hread (Z : σ → ℝ) : features Z counts = coefficientTensorPower Z d t :=
      prod_byCoordinateCounts Z _
    simp only [← hread, hUv]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hw counts
  have hsum := coefficientRankAtMost_weightedSum (fun i => coefficientTensorPower (U i) d) w
    (fun i => (hU i : CoefficientRankAtMost (U i) r).tensorPower d)
  rw [heq] at hsum
  rcases hsum with ⟨α, terms, a, b, c, hcard, h⟩
  have hdim : Module.finrank ℝ W ≤ (d + 1) ^ Fintype.card σ := by
    calc
      Module.finrank ℝ W ≤ Module.finrank ℝ (Count → ℝ) := Submodule.finrank_le W
      _ = _ := by simp only [Count, Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin]
  refine ⟨α, terms, a, b, c, hcard.trans ?_, h⟩
  simpa only [Fintype.card_fin] using Nat.mul_le_mul_right (r ^ d) hdim

end MatrixComplexity.BilinearAlgorithms
