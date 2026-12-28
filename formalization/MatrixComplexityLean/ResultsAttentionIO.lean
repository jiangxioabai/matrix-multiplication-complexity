import MatrixComplexityLean.TrafficWide
import MatrixComplexityLean.TrafficEmbedding

/-! # Exact attention with unrestricted communication

The finite bound applies to the least amount of traffic, including small admissible
memories. The matching power law is `square_growth`. See `mm_growth` for products
and `attention_bounds` for nonsquare attention.
-/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

theorem square_attention {C : ℝ} (spec : SpectralPlacement) (hc : 0 < C) (hn : 2 ≤ n)
    (hm : AdmissibleMemory M) (hb : (M:ℝ) ≤ C*n^2) :
    (n:ℝ)^2 + squareTerm n M ≤ (4 + squareFactor C) * cost (attention n n M) := by
  haveI : NeZero n := ⟨by omega⟩
  exact square_att_lower spec hn (lt_of_lt_of_le (by decide : 0 < 2) hm) hc hb
    (scalar_attention hm).minimum

end MatrixComplexity.Communication
