import MatrixComplexityLean.VerificationBilinearLower
import MatrixComplexityLean.VerificationRectangularUpper
import MatrixComplexityLean.VerificationRealBorderExponent

/-!
# The finite-size lower bounds for rectangular verification

The coefficient and matrix coordinate conventions agree entry by entry.
All bounds are witnessed by inputs on which the tree accepts. For a
nonempty claim, the comparison bound also follows directly from freezing,
without a regularity theorem from real geometry.
-/
noncomputable section
namespace MatrixComplexity.MatrixProductVerification
open Set Filter AnalyticRank BilinearAlgorithms ArithmeticPath DeltaRule
open scoped Topology

variable {X I J E : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype E]

theorem VerifiesBilinear.comparison [Nonempty E]
    {tree : ArithmeticDecisionTree X 0} {wire : X → ((I ⊕ J) ⊕ E)}
    {T : I × (J × E) → ℝ} (hver : VerifiesBilinear tree wire T)
    {k : ℕ} (hb : tree.Bounds (fun p => p.tests.length) k) : 1 ≤ k := by
  let read (q : ((I ⊕ J) → ℝ) × (E → ℝ)) := inputWithClaim q ∘ wire
  have hc : Continuous read :=
    continuous_pi fun i => (continuous_apply (wire i)).comp continuous_inputWithClaim
  obtain ⟨P,U,K,hP,_,_,_,⟨u,hu⟩,_,_,hi,ha,hz⟩ :=
    tree.exists_frozen_arithmetic_path read hc _ (joinedValue_continuous T)
      (fun u z => by simp only [read,inputWithClaim_elim]; exact hver u z)
  have h := hb P (tree.mem_allPaths _ _ _ hP) _ (ha u hu)
  change P.tests.length ≤ k at h
  by_contra! hn
  have ht : P.tests = [] := List.length_eq_zero_iff.mp (by omega)
  have hnear : ∀ᶠ z in 𝓝[≠] (joinedValue T u), z ∈ K :=
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hi _ hu))
  obtain ⟨z,hzK,hne⟩ := (hnear.and (show ∀ᶠ z in 𝓝[≠] (joinedValue T u),
    z ≠ joinedValue T u from self_mem_nhdsWithin)).exists
  exact hne ((hz u hu z hzK).mp (by simp [equalities,ht,Program.equalityPotential]))

abbrev VerifyEntries (m d n : ℕ) :=
  (Fin m × Fin d) ⊕ ((Fin d × Fin n) ⊕ (Fin m × Fin n))

def matrixWire {m d n : ℕ} : VerifyEntries m d n →
    ((Fin m × Fin d) ⊕ (Fin d × Fin n)) ⊕ (Fin m × Fin n)
  | .inl x => .inl (.inl x)
  | .inr (.inl y) => .inl (.inr y)
  | .inr (.inr z) => .inr z

def productTensor (m d n : ℕ) : TensorCoordinates m d n → ℝ :=
  coefficientTensor (matrixProductPairing (K := ℝ))

theorem bilinearValue_productTensor {m d n : ℕ}
    (A : Mat m d ℝ) (B : Mat d n ℝ) (i : Fin m) (j : Fin n) :
    bilinearValue (productTensor m d n) (fun a => A a.1 a.2)
      (fun b => B b.1 b.2) (i,j) = (A * B) i j := by
  simp [bilinearValue,productTensor,coefficientTensor,coefficientFlattening,
    matrixProductPairing_matrixUnit,Fintype.sum_prod_type,ite_mul,
    Matrix.mul_apply,ite_and]

theorem VerifiesRectangular.bilinear {N d : ℕ} {T : RectangularVerifier N d}
    (hv : VerifiesRectangular T) :
    VerifiesBilinear T matrixWire (productTensor N d N) := by
  intro u z
  let A : Mat N d ℝ := Matrix.of (fun i j => u (.inl (i,j)))
  let B : Mat d N ℝ := Matrix.of (fun i j => u (.inr (i,j)))
  let C : Mat N N ℝ := Matrix.of (fun i j => z (i,j))
  have he : Sum.elim u z ∘ matrixWire = Sum.elim (fun i => A i.1 i.2)
      (Sum.elim (fun j => B j.1 j.2) (fun l => C l.1 l.2)) := by
    funext a
    rcases a with _|(_|_) <;> rfl
  have hj (i j : Fin N) : joinedValue (productTensor N d N) u (i,j) = (A * B) i j :=
    bilinearValue_productTensor A B i j
  rw [he,hv A B C]
  constructor
  · intro h
    funext ⟨i,j⟩
    rw [hj,h]
    rfl
  · intro h
    ext i j
    rw [← hj,← h]
    rfl

/-- Theorem 4.1(1) with the actual path and its witnessing input. -/
theorem rectangular_accepting_path (wilkie : Wilkie) (smooth : SmoothCellDecomposition)
    {a : ℝ} (ha : 0 < a) (_ha' : a ≤ 1) {N : ℕ} (hN : 2 ≤ N)
    (T : RectangularVerifier N ⌈(N : ℝ) ^ a⌉₊) (hT : VerifiesRectangular T) :
    ∃ P ∈ T.paths .empty [], (∃ q, P.realized q) ∧
      ⌈(N : ℝ) ^ rectangularRankExponent a / 6⌉₊ ≤ P.program.nonlinearCount := by
  obtain ⟨P,U,hP,_,⟨u,hu⟩,ha',_,hr⟩ :=
    accepting_path_border_bound wilkie smooth _ _ _ hT.bilinear
  exact ⟨P,hP,⟨_,ha' u hu⟩,ceil_nonlinear_lowerBound_of_realCoefficientBorder hN ha.le hr⟩

theorem rectangular_work_bound (wilkie : Wilkie) (smooth : SmoothCellDecomposition)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {N : ℕ} (hN : 2 ≤ N)
    (T : RectangularVerifier N ⌈(N : ℝ) ^ a⌉₊) (hT : VerifiesRectangular T)
    {k : ℕ} (hb : T.Bounds ArithmeticPath.work k) :
    (N : ℝ) ^ rectangularRankExponent a ≤ 6 * (k : ℝ) := by
  obtain ⟨P,hP,⟨q,hq⟩,hl⟩ := rectangular_accepting_path wilkie smooth ha ha' hN T hT
  have hpk := hb _ (T.mem_allPaths _ _ _ hP) _ hq
  have hk := hl.trans (P.program.nonlinear_le_work.trans
    ((Nat.le_add_right _ _).trans hpk))
  have h := (div_le_iff₀ (by norm_num : (0:ℝ) < 6)).mp (Nat.ceil_le.mp hk)
  rwa [mul_comm] at h

end MatrixComplexity.MatrixProductVerification
