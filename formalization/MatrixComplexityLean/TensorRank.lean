import MatrixComplexityLean.BorderRank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix

/-!
# Tensor flattenings and rank lower bounds

Flattening a tensor along one input gives a matrix whose rank is at most the
number of rank-one terms in any decomposition. This elementary obstruction is
the starting point for several tensor-rank and border-rank arguments.
-/

noncomputable section

namespace MatrixComplexity
namespace BilinearAlgorithms

variable {K : Type*} [Field K]

/-- The matrix unit at the coordinate `(i,j)`. -/
def matrixUnit {m n : ℕ} (i : Fin m) (j : Fin n) : Mat m n K :=
  fun a b => if a = i ∧ b = j then (1 : K) else 0

@[simp] theorem matrixUnit_apply {m n : ℕ} (i : Fin m) (j : Fin n)
    (a : Fin m) (b : Fin n) :
    matrixUnit (K := K) i j a b = if a = i ∧ b = j then (1 : K) else 0 := rfl

/-- Coefficients of a trilinear form, flattened along its first matrix input. -/
def coefficientFlattening {m n p : ℕ}
    (T : Mat m n K → Mat n p K → Mat m p K → K) :
    Matrix (Fin m × Fin n) ((Fin n × Fin p) × (Fin m × Fin p)) K :=
  fun a bc =>
    T (matrixUnit a.1 a.2) (matrixUnit bc.1.1 bc.1.2)
      (matrixUnit bc.2.1 bc.2.2)

/-- The square flattening minor obtained by fixing any output coordinate. -/
def selectedFlatteningColumn {m n p : ℕ} (hp : 0 < p)
    (a : Fin m × Fin n) :
    (Fin n × Fin p) × (Fin m × Fin p) :=
  ((a.2, ⟨0, hp⟩), (a.1, ⟨0, hp⟩))

def selectedFlatteningMinor {m n p : ℕ} (hp : 0 < p)
    (T : TrilinearForm (K := K) m n p) : Matrix (Fin m × Fin n) (Fin m × Fin n) K :=
  (coefficientFlattening T).submatrix id (selectedFlatteningColumn hp)

/-- A finite rank-one decomposition factors the coefficient flattening through
its set of terms, so the flattening rank is bounded by the number of terms. -/
theorem coefficientFlattening_rank_le {m n p : ℕ}
    {T : Mat m n K → Mat n p K → Mat m p K → K}
    (D : Decomposition T ι) :
    (coefficientFlattening T).rank ≤ D.terms.card := by
  classical
  let I := {t : ι // t ∈ D.terms}
  let U : Matrix (Fin m × Fin n) I K :=
    fun a t => D.left t.1 (matrixUnit a.1 a.2)
  let V : Matrix I ((Fin n × Fin p) × (Fin m × Fin p)) K :=
    fun t bc =>
      D.right t.1 (matrixUnit bc.1.1 bc.1.2) *
        D.output t.1 (matrixUnit bc.2.1 bc.2.2)
  have hfactor : coefficientFlattening T = U * V := by
    ext a bc
    change T (matrixUnit a.1 a.2) (matrixUnit bc.1.1 bc.1.2)
        (matrixUnit bc.2.1 bc.2.2) =
      ∑ t : I,
        D.left t.1 (matrixUnit a.1 a.2) *
          (D.right t.1 (matrixUnit bc.1.1 bc.1.2) *
            D.output t.1 (matrixUnit bc.2.1 bc.2.2))
    rw [D.correct]
    simp_rw [mul_assoc]
    rw [← Finset.sum_attach]
    simp [I]
  calc
    (coefficientFlattening T).rank = (U * V).rank := by rw [hfactor]
    _ ≤ U.rank := Matrix.rank_mul_le_left U V
    _ ≤ Fintype.card I := Matrix.rank_le_card_width U
    _ = D.terms.card := by simp [I]

/-- Evaluating the matrix multiplication form on matrix units selects the
matching row, inner, and output coordinates. -/
theorem matrixProductPairing_matrixUnit {m n p : ℕ}
    (i : Fin m) (k : Fin n) (k' : Fin n) (j : Fin p)
    (i' : Fin m) (j' : Fin p) :
    matrixProductPairing (K := K) (matrixUnit i k) (matrixUnit k' j)
        (matrixUnit i' j') =
      if i = i' ∧ k = k' ∧ j = j' then (1 : K) else 0 := by
  classical
  unfold matrixProductPairing
  rw [Finset.sum_eq_single (i, (j, k))]
  · simp [matrixUnit]
    by_cases hi : i = i' <;> by_cases hk : k = k' <;> by_cases hj : j = j' <;>
      simp_all [and_comm]
  · intro t ht hne
    rcases t with ⟨i₀, j₀, k₀⟩
    by_cases hi : i₀ = i
    · subst i₀
      by_cases hj : j₀ = j
      · subst j₀
        by_cases hk : k₀ = k
        · subst k₀
          exact (hne rfl).elim
        · simp [matrixUnit, hk]
      · simp [matrixUnit, hj]
    · simp [matrixUnit, hi]
  · simp

/-- A coefficient flattening of matrix multiplication has rank at least the
dimension `m*n` of its first input, provided the output dimension is nonzero. -/
theorem matrixProductPairing_flattening_rank_lower_bound {m n p : ℕ}
    (hp : 0 < p) :
    m * n ≤
      (coefficientFlattening
        (matrixProductPairing (K := K) (m := m) (n := n) (p := p))).rank := by
  classical
  let j₀ : Fin p := ⟨0, hp⟩
  let selectColumn : (Fin m × Fin n) →
      (Fin n × Fin p) × (Fin m × Fin p) :=
    fun a => ((a.2, j₀), (a.1, j₀))
  let M := coefficientFlattening
    (matrixProductPairing (K := K) (m := m) (n := n) (p := p))
  have hsub : M.submatrix id selectColumn = 1 := by
    ext a b
    simp [M, selectColumn, j₀, coefficientFlattening,
      matrixProductPairing_matrixUnit, Matrix.one_apply]
    by_cases hab : a = b
    · subst b
      simp
    · have hparts : ¬(a.1 = b.1 ∧ a.2 = b.2) := by
        intro h
        exact hab (Prod.ext h.1 h.2)
      simp [hab, hparts]
  calc
    m * n = Fintype.card (Fin m × Fin n) := by simp
    _ = (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) K).rank := by simp
    _ = (M.submatrix id selectColumn).rank := by rw [hsub]
    _ ≤ M.rank := Matrix.rank_submatrix_le M id selectColumn

/-- Every exact bilinear algorithm for matrix multiplication uses at least
`m*n` scalar products when the output dimension is positive. -/
theorem matrixProductPairing_rank_lower_bound {m n p r : ℕ}
    (hp : 0 < p)
    (hT : RankAtMost
      (matrixProductPairing (K := K) (m := m) (n := n) (p := p)) r) :
    m * n ≤ r := by
  rcases hT with ⟨ι, D, hcard⟩
  calc
    m * n ≤
        (coefficientFlattening
          (matrixProductPairing (K := K) (m := m) (n := n) (p := p))).rank :=
      matrixProductPairing_flattening_rank_lower_bound hp
    _ ≤ D.terms.card := coefficientFlattening_rank_le D
    _ ≤ r := hcard

/-- The selected matrix multiplication flattening minor is the identity. -/
theorem matrixProductPairing_selectedFlatteningMinor_eq_one {m n p : ℕ}
    (hp : 0 < p) :
    selectedFlatteningMinor hp
      (matrixProductPairing (K := K) (m := m) (n := n) (p := p)) = 1 := by
  classical
  ext a b
  simp [selectedFlatteningMinor, selectedFlatteningColumn, coefficientFlattening,
    matrixProductPairing_matrixUnit, Matrix.one_apply]
  by_cases hab : a = b
  · subst b
    simp
  · have hparts : ¬(a.1 = b.1 ∧ a.2 = b.2) := by
      intro h
      exact hab (Prod.ext h.1 h.2)
    simp [hab, hparts]

/-- The determinant of the selected flattening minor varies continuously with
the trilinear form over a topological ring. -/
theorem continuous_selectedFlatteningMinor_det {m n p : ℕ}
    [TopologicalSpace K] [IsTopologicalRing K]
    (hp : 0 < p) :
    Continuous (fun T : TrilinearForm (K := K) m n p =>
      (selectedFlatteningMinor hp T).det) := by
  classical
  apply Continuous.matrix_det
  apply continuous_matrix
  intro a b
  have hEval : Continuous (fun T : TrilinearForm (K := K) m n p =>
      T (matrixUnit a.1 a.2) (matrixUnit b.2 ⟨0, hp⟩)
        (matrixUnit b.1 ⟨0, hp⟩)) :=
    ((continuous_apply (matrixUnit b.1 ⟨0, hp⟩)).comp
      ((continuous_apply (matrixUnit b.2 ⟨0, hp⟩)).comp
        (continuous_apply (matrixUnit a.1 a.2)))).congr (fun _ => rfl)
  simpa [selectedFlatteningMinor, selectedFlatteningColumn, coefficientFlattening]
    using hEval

/-- Below `m*n`, the selected flattening determinant vanishes on every form
admitting a rank-`r` decomposition. -/
theorem selectedFlatteningMinor_det_eq_zero_of_rankAtMost {m n p r : ℕ}
    (hp : 0 < p) (hr : r < m * n)
    {T : TrilinearForm (K := K) m n p}
    (hT : RankAtMost T r) :
    (selectedFlatteningMinor hp T).det = 0 := by
  classical
  rcases hT with ⟨ι, D, hcard⟩
  let F := selectedFlatteningMinor hp T
  have hrank : F.rank ≤ r := by
    calc
      F.rank ≤ (coefficientFlattening T).rank := by
        dsimp [F, selectedFlatteningMinor]
        exact Matrix.rank_submatrix_le _ _ _
      _ ≤ D.terms.card := coefficientFlattening_rank_le D
      _ ≤ r := hcard
  have hdim : Fintype.card (Fin m × Fin n) = m * n := by simp
  have hlt : F.rank < Fintype.card (Fin m × Fin n) := by
    rw [hdim]
    exact lt_of_le_of_lt hrank hr
  by_contra hdet
  have hfull : F.rank = Fintype.card (Fin m × Fin n) :=
    Matrix.rank_of_det_ne_zero hdet
  rw [hfull] at hlt
  exact (Nat.lt_irrefl _ hlt)

/-- Over a Hausdorff topological field, the topological border rank of matrix
multiplication is at least `m*n`. Over `ℝ` with its standard topology this is
the Euclidean border-rank bound. The proof uses a flattening minor determinant
as a continuous invariant. -/
theorem matrixProductPairing_topologicalBorderRank_lower_bound {m n p r : ℕ}
    [TopologicalSpace K] [T2Space K] [IsTopologicalRing K]
    (hp : 0 < p)
    (hT : TopologicalBorderRankAtMost
      (matrixProductPairing (K := K) (m := m) (n := n) (p := p)) r) :
    m * n ≤ r := by
  classical
  by_contra hbound
  have hr : r < m * n := Nat.lt_of_not_ge hbound
  let I : TrilinearForm (K := K) m n p → K :=
    fun T => (selectedFlatteningMinor hp T).det
  have hzero : ∀ S, RankAtMost S r → I S = 0 := by
    intro S hS
    exact selectedFlatteningMinor_det_eq_zero_of_rankAtMost hp hr hS
  have hI : I (matrixProductPairing (K := K) (m := m) (n := n) (p := p)) = 0 :=
    continuous_invariant_eq_zero_of_topologicalBorderRankAtMost
      I (continuous_selectedFlatteningMinor_det hp) hzero hT
  have hone : I (matrixProductPairing (K := K) (m := m) (n := n) (p := p)) = 1 := by
    simp [I, matrixProductPairing_selectedFlatteningMinor_eq_one hp]
  exact one_ne_zero (hone.symm.trans hI)

end BilinearAlgorithms
end MatrixComplexity
