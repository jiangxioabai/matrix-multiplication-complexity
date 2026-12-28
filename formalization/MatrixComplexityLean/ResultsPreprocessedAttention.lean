import MatrixComplexityLean.PreprocessedExponent
import MatrixComplexityLean.PreprocessedExponentials
import MatrixComplexityLean.PreprocessedOnline

/-!
# Preprocessed Softmax Attention Is as Hard as Matrix Multiplication

The positive width and cache size are indexed as d+1 and n+1.
The number of queries b is unrestricted. All three clauses use the
same notion of cost and the same ordered real circuit primitives.
-/

noncomputable section

namespace MatrixComplexity.PreprocessedAttention

open FirstOrder Set MeasureTheory Functional Tame MatrixProductVerification

/-- The three assertions of Theorem 2.2. -/
theorem preprocessed_attention (wilkie : Wilkie)
    (n d : ℕ) :
    (∃ Z : Set (Keys n d), volume Z = 0 ∧ ∀ k ∉ Z, ∀ b : ℕ, LocalLower k b) ∧
    (∀ (b : ℕ) (k : Keys n d) (v : Fin (n+1) → ℝ),
      cacheCost b k v ≤ productCost b (d+1) n + 4*b*n + b) ∧
    ∀ b : ℕ, ∃ Z : Set (Keys n d), globalViolations b n d ⊆ Z ∧
      IsClosed Z ∧ IsNowhereDense Z ∧ volume Z = 0 ∧
      ∀ (L : Language.{0,0}) [L.Structure ℝ], ExpField L → OMinimal L → Definable univ L Z :=
  ⟨uniform_local_lower wilkie n d,cache_upper,
    fun b => global_exceptional_set wilkie b n d⟩

end MatrixComplexity.PreprocessedAttention
