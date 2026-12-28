import MatrixComplexityLean.HigherStrassenWork
import MatrixComplexityLean.HigherTensorWork
import MatrixComplexityLean.HigherScoreRank
import MatrixComplexityLean.NaturalWorkGrowth

/-! # Finite global witnesses, optimal unary counts and uniform local lower bounds -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open DeltaRule DeltaRule.RectangularRankPowerProgram AsymptoticCosts

def witness (mode : Kind) (n d : ℕ) := match mode with
  | .strassen => strassenWork n d
  | .tensor => n^3*(3*d)+6*n^3+n

theorem global_witness (mode : Kind) (n d : ℕ) [NeZero n] :
    Budget univ (attention (n:=n) (d:=d) mode) (witness mode n d) (need mode n) := by
  cases mode with
  | strassen => exact strassen_circuit _ _
  | tensor => exact tensor_circuit (naive_cp n d)

theorem attained (mode : Kind) (n d : ℕ) [NeZero n] :
    EAC univ (attention (n:=n) (d:=d) mode) (size mode n d) :=
  csInf_mem (s:={s | EAC univ (attention (n:=n) (d:=d) mode) s})
    ⟨_,(global_witness mode n d).eac⟩

theorem size_le {mode : Kind} (h : EAC univ (attention (n:=n) (d:=d) mode) s) :
    size mode n d ≤ s := csInf_le (s:={t | EAC univ (attention (n:=n) (d:=d) mode) t})
      (OrderBot.bddBelow _) h

theorem trans_optimal (mode : Kind) (n d : ℕ) [NeZero n] [NeZero d] :
    transSize mode n d = need mode n := by
  let S := {t | TC univ (attention (n:=n) (d:=d) mode) t}
  have hu : need mode n ∈ S := ⟨_,global_witness mode n d⟩
  exact le_antisymm (csInf_le (OrderBot.bddBelow _) hu)
    (combined_lower isOpen_univ univ_nonempty (mode:=mode) (n:=n) (d:=d)
      (csInf_mem (s:=S) ⟨_,hu⟩))

theorem theorem_3_5 (n d : ℕ) [NeZero n] [NeZero d] :
    transSize .strassen n d = 3*n^2+1-4*n ∧ transSize .tensor n d = n^3-n :=
  ⟨trans_optimal _ _ _,trans_optimal _ _ _⟩

theorem cubic (n d : ℕ) [NeZero n] [NeZero d] :
    n^3 - n ≤ size .tensor n d ∧ size .tensor n d ≤ (3*d+7)*n^3 := by
  refine ⟨tensor_lower isOpen_univ univ_nonempty (attained _ _ _),
    (size_le (tensor_circuit (naive_cp n d)).eac).trans ?_⟩
  have h : n ≤ n^3 := Nat.le_self_pow (by decide) n
  nlinarith

theorem tile_rank {u v w : ℕ} :
    rectRank (n*u) (d*v) (m*w) ≤ rectRank n d m * (u*w*v) :=
  rectRank_le ⟨rectangularCoefficientProduct (rectRank_spec n d m).some
    (entrywiseRectangularCoefficients u v w)⟩

theorem finite_lower [NeZero d] {U : Set (Data (Input n d))}
    (hn : 2 ≤ n) (ho : IsOpen U) (hu : U.Nonempty)
    (he : EAC U (attention .strassen) s) :
    rectRank n n n ≤ 4608*s ∧ rectRank n d n ≤ 4*s := by
  have h₁ := theorem_3_1 hn ho hu he
  have h₂ := theorem_3_2 hn ho hu he
  have h₃ : n ≤ (n-1)*2 := by omega
  have h₄ : n ≤ n*1 := by simp
  have h₅ : d ≤ d*1 := by simp
  refine ⟨((rectRank_mono h₄ h₃ h₃).trans tile_rank).trans ?_,
    ((rectRank_mono h₄ h₅ h₃).trans tile_rank).trans ?_⟩ <;> omega

end MatrixComplexity.TensorAttention
