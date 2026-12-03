import MatrixComplexityLean.TensorRank
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Complex.Basic

/-!
# Coefficient tensors and border rank

The Zariski closure of a set of tensors is the common zero locus of all
polynomials vanishing on that set. This lets us compare the real coefficient
limit used by the verification and prediction reductions with complex
Zariski border rank.
-/

namespace MatrixComplexity
namespace BilinearAlgorithms

abbrev TensorCoordinates (m n p : ℕ) :=
  (Fin m × Fin n) × ((Fin n × Fin p) × (Fin m × Fin p))

/-- The coefficient of a trilinear form in three matrix-unit bases. -/
def coefficientTensor {K : Type*} [Field K] {m n p : ℕ}
    (T : TrilinearForm (K := K) m n p) : TensorCoordinates m n p → K :=
  fun t => coefficientFlattening T t.1 t.2

section Coordinates

variable {I J L : Type*} {K : Type*} [CommSemiring K]

/-- A coefficient tensor has rank at most `r` if it is a sum of at most `r`
outer products of three vectors. -/
def CoefficientRankAtMost (T : I × (J × L) → K) (r : ℕ) : Prop :=
  ∃ (ι : Type) (terms : Finset ι) (a : ι → I → K)
      (b : ι → J → K) (c : ι → L → K),
    terms.card ≤ r ∧ ∀ t, T t = ∑ i ∈ terms, a i t.1 * b i t.2.1 * c i t.2.2

theorem CoefficientRankAtMost.map {F : Type*} [CommSemiring F]
    {T : I × (J × L) → K} {r : ℕ}
    (hT : CoefficientRankAtMost T r) (f : K →+* F) :
    CoefficientRankAtMost (fun t => f (T t)) r := by
  rcases hT with ⟨ι, terms, a, b, c, hcard, h⟩
  exact ⟨ι, terms, fun i x => f (a i x), fun i y => f (b i y),
    fun i z => f (c i z), hcard, fun t => by simp only [h t, map_sum, map_mul]⟩

end Coordinates

section Zariski

variable {K : Type*} [CommSemiring K] {σ : Type*}

/-- Membership in the Zariski closure of a set of points in affine coordinates. -/
def InZariskiClosure (S : Set (σ → K)) (x : σ → K) : Prop :=
  ∀ p : MvPolynomial σ K,
    (∀ y ∈ S, MvPolynomial.eval y p = 0) → MvPolynomial.eval x p = 0

theorem inZariskiClosure_of_mem {S : Set (σ → K)} {x : σ → K} (h : x ∈ S) :
    InZariskiClosure S x :=
  fun _ hp => hp x h

/-- A continuous scalar extension sends any limit of points in `S` to the
Zariski closure of any set containing their images. -/
theorem inZariskiClosure_of_mem_closure {F : Type*} [CommSemiring F]
    [TopologicalSpace K] [TopologicalSpace F] [IsTopologicalSemiring F] [T2Space F]
    (f : K →+* F) (hf : Continuous f)
    {S : Set (σ → K)} {S' : Set (σ → F)} {x : σ → K}
    (hmap : ∀ y ∈ S, (fun i => f (y i)) ∈ S') (hx : x ∈ closure S) :
    InZariskiClosure S' (fun i => f (x i)) := by
  intro p hp
  let e : (σ → K) → F := fun y => MvPolynomial.eval (fun i => f (y i)) p
  have he : Continuous e :=
    p.continuous_eval.comp (continuous_pi fun i => hf.comp (continuous_apply i))
  have hclosed : IsClosed (e ⁻¹' ({0} : Set F)) := isClosed_singleton.preimage he
  have hsub : S ⊆ e ⁻¹' ({0} : Set F) := fun y hy => by
    change MvPolynomial.eval (fun i => f (y i)) p ∈ ({0} : Set F)
    simpa using hp _ (hmap y hy)
  exact Set.mem_singleton_iff.mp (hclosed.closure_subset_iff.mpr hsub hx)

end Zariski

section MatrixTensor

variable {K : Type*} [Field K] {m n p r : ℕ}

theorem coefficientRankAtMost_of_rankAtMost
    {T : TrilinearForm (K := K) m n p} (hT : RankAtMost T r) :
    CoefficientRankAtMost (coefficientTensor T) r := by
  rcases hT with ⟨ι, D, hcard⟩
  exact ⟨ι, D.terms,
    fun i a => D.left i (matrixUnit a.1 a.2),
    fun i b => D.right i (matrixUnit b.1 b.2),
    fun i c => D.output i (matrixUnit c.1 c.2),
    hcard, fun _ => D.correct _ _ _⟩

theorem continuous_coefficientTensor [TopologicalSpace K] :
    Continuous (coefficientTensor (K := K) (m := m) (n := n) (p := p)) := by
  apply continuous_pi
  intro t
  exact (continuous_apply (matrixUnit t.2.2.1 t.2.2.2)).comp
    ((continuous_apply (matrixUnit t.2.1.1 t.2.1.2)).comp
      (continuous_apply (matrixUnit t.1.1 t.1.2)))

/-- A rank bound in the pointwise topology implies the corresponding rank
bound in the coefficient topology. -/
theorem coefficientBorderRankAtMost_of_topologicalBorderRankAtMost [TopologicalSpace K]
    {T : TrilinearForm (K := K) m n p} (hT : TopologicalBorderRankAtMost T r) :
    coefficientTensor T ∈ closure {x | CoefficientRankAtMost x r} := by
  let S : Set (TensorCoordinates m n p → K) := {x | CoefficientRankAtMost x r}
  have hclosed : IsClosed (coefficientTensor ⁻¹' closure S) :=
    isClosed_closure.preimage continuous_coefficientTensor
  apply hclosed.closure_subset_iff.mpr _ hT
  intro U hU
  exact subset_closure (coefficientRankAtMost_of_rankAtMost hU)

/-- Real coefficientwise border rank bounds complex Zariski border rank from
above, as used in the verification and Top-1 lower bound reductions. -/
theorem complexZariskiBorderRankAtMost_of_realCoefficientBorderRankAtMost
    {T : TensorCoordinates m n p → ℝ}
    (hT : T ∈ closure {x | CoefficientRankAtMost x r}) :
    InZariskiClosure {x : TensorCoordinates m n p → ℂ | CoefficientRankAtMost x r}
      (fun i => (T i : ℂ)) :=
  inZariskiClosure_of_mem_closure Complex.ofRealHom Complex.continuous_ofReal
    (fun _ h => CoefficientRankAtMost.map h Complex.ofRealHom) hT

end MatrixTensor
end BilinearAlgorithms
end MatrixComplexity
