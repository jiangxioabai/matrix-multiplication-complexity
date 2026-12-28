import MatrixComplexityLean.RegularCylinders
import MatrixComplexityLean.VerificationRectangularLower
import MatrixComplexityLean.RectangularProductCosts

/-!
# Deterministic verification of real matrix products

Theorem 3.1 and Theorem 4.1(1) follow from o-minimality of the real
exponential field. The cylindrical regularity step is proved below.
Here we take the minima in each model separately and handle the
conditional finite geometric border-rank bound in Corollary 4.5.
-/
noncomputable section
namespace MatrixComplexity.MatrixProductVerification
open Set Filter AnalyticRank BilinearAlgorithms DeltaRule AsymptoticCosts
open scoped Topology

section
open ArithmeticPath
variable {X I J E : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype E]

theorem accepting_path_of_wilkie (wilkie : Wilkie)
    (tree : ArithmeticDecisionTree X 0) (wire : X → ((I ⊕ J) ⊕ E))
    (T : I × (J × E) → ℝ) (hver : VerifiesBilinear tree wire T) :
    ∃ (P : ArithmeticPath X) (U : Set ((I ⊕ J) → ℝ)),
      P ∈ tree.paths .empty [] ∧ IsOpen U ∧ U.Nonempty ∧
      (∀ u ∈ U, P.realized (Sum.elim u (joinedValue T u) ∘ wire)) ∧
      P.program.nonlinearCount ≤ tree.nonlinearBound ∧
      T ∈ closure {M | CoefficientRankAtMost M (6 * P.program.nonlinearCount)} :=
  accepting_path_border_bound wilkie Tame.Regular.smooth_decomposition tree wire T hver

theorem rectangular_path_of_wilkie (wilkie : Wilkie)
    {a : ℝ} (ha : 0 < a) (_ha' : a ≤ 1) {N : ℕ} (hN : 2 ≤ N)
    (T : RectangularVerifier N ⌈(N : ℝ) ^ a⌉₊) (hT : VerifiesRectangular T) :
    ∃ P ∈ T.paths .empty [], (∃ q, P.realized q) ∧
      ⌈(N : ℝ) ^ rectangularRankExponent a / 6⌉₊ ≤ P.program.nonlinearCount :=
  rectangular_accepting_path wilkie Tame.Regular.smooth_decomposition ha _ha' hN T hT

theorem rectangular_work_of_wilkie (wilkie : Wilkie)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {N : ℕ} (hN : 2 ≤ N)
    (T : RectangularVerifier N ⌈(N : ℝ) ^ a⌉₊) (hT : VerifiesRectangular T)
    {k : ℕ} (hb : T.Bounds ArithmeticPath.work k) :
    (N : ℝ) ^ rectangularRankExponent a ≤ 6 * (k : ℝ) :=
  rectangular_work_bound wilkie Tame.Regular.smooth_decomposition ha ha' hN T hT hb

end

def verificationBounds (M : VerifierModel) (N d : ℕ)
    (measure : ArithmeticPath (VerifyEntries N d N) → ℕ) : Set ℕ :=
  {k | ∃ T : RectangularVerifier N d, VerifiesRectangular T ∧ T.Legal M ∧ T.Bounds measure k}

def verificationCost (M : VerifierModel) (N d : ℕ) :=
  sInf (verificationBounds M N d ArithmeticPath.work)

def comparisonCost (M : VerifierModel) (N d : ℕ) :=
  sInf (verificationBounds M N d (fun p => p.tests.length))

theorem rectangular_construct {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    ∃ T : RectangularVerifier N ⌈(N : ℝ) ^ a⌉₊,
      VerifiesRectangular T ∧ (∀ M, T.Legal M) ∧ T.comparisonBound = 1 ∧
      T.maximumCost = minimumProductWork N ⌈(N : ℝ) ^ a⌉₊ N + 3 * (N*N) + 1 := by
  obtain ⟨n,P,out,hc,hp⟩ := rectangularProductWork_mem ha N
  obtain ⟨T,hwork,htest,hlegal,hcorrect⟩ :=
    exists_legal_arithmeticDecisionTree_verifier P out hp
  exact ⟨T,hcorrect,hlegal,htest,by rw [hwork,hc]⟩

/-- Theorem 4.1(3). Every claimed output has at least one coordinate
when N is positive. The lower bound does not require o-minimality. -/
theorem minimum_comparisons_eq_one (M : VerifierModel) {a : ℝ} (ha : 0 < a)
    (_ha' : a ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    comparisonCost M N ⌈(N : ℝ) ^ a⌉₊ = 1 := by
  letI : NeZero N := ⟨by omega⟩
  obtain ⟨T,hT,hl,hc,_⟩ := rectangular_construct ha.le N
  have h : 1 ∈ verificationBounds M N ⌈(N : ℝ) ^ a⌉₊ (fun p => p.tests.length) :=
    ⟨T,hT,hl M,hc ▸ T.bounds_comparisons⟩
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) h) (le_csInf ⟨_,h⟩ ?_)
  rintro k ⟨R,hr,_,hb⟩
  exact hr.bilinear.comparison hb

theorem verification_cost_bounds (wilkie : Wilkie)
    (M : VerifierModel) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {N : ℕ} (hN : 2 ≤ N) :
    let d := ⌈(N : ℝ) ^ a⌉₊
    (N : ℝ) ^ rectangularRankExponent a ≤ 6 * (verificationCost M N d : ℝ) ∧
    verificationCost M N d ≤ minimumProductWork N d N + 3 * (N*N) + 1 := by
  intro d
  obtain ⟨T,hT,hl,_,hc⟩ := rectangular_construct ha.le N
  have h : T.maximumCost ∈ verificationBounds M N d ArithmeticPath.work :=
    ⟨T,hT,hl M,T.bounds_work⟩
  have hmin : verificationCost M N d ∈ verificationBounds M N d ArithmeticPath.work :=
    csInf_mem ⟨_,h⟩
  obtain ⟨R,hr,_,hb⟩ := hmin
  exact ⟨rectangular_work_of_wilkie wilkie ha ha' hN R hr hb,
    (csInf_le (OrderBot.bddBelow _) h).trans hc.le⟩

/-- Theorem 4.1(2). The two constructors of M give the arithmetic and
the exponential-logarithmic models. The exponent on the right uses
the paper's big-O infimum for minimum multiplication work. -/
theorem optimal_verification_growth (wilkie : Wilkie)
    (M : VerifierModel) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ N : ℕ in atTop,
      (verificationCost M N ⌈(N : ℝ) ^ a⌉₊ : ℝ) =
        (N : ℝ) ^ (multiplicationExponent a + e N) := by
  rw [multiplicationExponent_eq_rankExponent ha.le]
  refine verification_growth_of_finite_bounds (two_le_rectangularRankExponent ha.le)
    (minimumProductWork_upper ha.le) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hn
    exact (verification_cost_bounds wilkie M ha ha' hn).1
  · filter_upwards [eventually_ge_atTop 2] with N hn
    have h := (verification_cost_bounds wilkie M ha ha' hn).2
    rw [Real.rpow_two, pow_two]
    exact_mod_cast h

theorem square_verification_growth (wilkie : Wilkie)
    (M : VerifierModel) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ N : ℕ in atTop,
      (verificationCost M N N : ℝ) = (N : ℝ) ^ (multiplicationExponent 1 + e N) := by
  simpa using optimal_verification_growth wilkie M zero_lt_one le_rfl

/-- The numerical geometric rank hypothesis in the paper, stated
directly in the complex Zariski topology of coefficient tensors. -/
def GeometricNineFourths : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ r : ℕ,
    InZariskiClosure {x : TensorCoordinates N N N → ℂ | CoefficientRankAtMost x r}
      (fun i => (productTensor N N N i : ℂ)) → (N : ℝ) ^ ((9:ℝ)/4) ≤ (r : ℝ)

/-- Corollary 4.5, finite size. No numerical hypothesis is needed
for Theorems 3.1 and 4.1. -/
theorem conditional_square_gate_bound (wilkie : Wilkie)
    (geometric : GeometricNineFourths) {N : ℕ} (hN : 2 ≤ N)
    (T : RectangularVerifier N N) (hT : VerifiesRectangular T) :
    ∃ P ∈ T.paths .empty [], (∃ q, P.realized q) ∧
      ⌈(N : ℝ) ^ ((9:ℝ)/4) / 6⌉₊ ≤ P.program.nonlinearCount := by
  obtain ⟨P,U,hP,_,⟨u,hu⟩,hp,_,hr⟩ :=
    accepting_path_of_wilkie wilkie _ _ _ hT.bilinear
  have h := geometric N hN _ (complexZariskiBorderRankAtMost_of_realCoefficientBorderRankAtMost hr)
  exact ⟨P,hP,⟨_,hp u hu⟩,ceil_nonlinear_lowerBound_of_rank_bounds h (by simp)⟩

/-- Corollary 4.5, asymptotic part. The exponent equality alone
suffices for this part by Theorem 4.1. -/
theorem conditional_square_growth (wilkie : Wilkie)
    (hω : multiplicationExponent 1 = 9 / 4) (M : VerifierModel) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ N : ℕ in atTop,
      (verificationCost M N N : ℝ) = (N : ℝ) ^ ((9:ℝ)/4 + e N) := by
  rw [← hω]
  exact square_verification_growth wilkie M

end MatrixComplexity.MatrixProductVerification
