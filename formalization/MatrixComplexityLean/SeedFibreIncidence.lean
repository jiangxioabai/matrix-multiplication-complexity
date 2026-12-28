import MatrixComplexityLean.SeedFibreDimension

/-! # An incidence chart of the linear sections that meet a zero germ -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

namespace Dimension
open Slice
local notation "ι" => RingHom.id ℝ
variable {f : (I → ℝ) → A → ℝ} {E : Set (I → ℝ)}
variable (j : J)

abbrev Free (I : Type) (j : J) := J ⊕ ({k : J // k ≠ j} × I)
abbrev Data (I : Type) (j : J) := I ⊕ Free I j

def axis (v : Data I j → ℝ) (k : J) := v (.inr (.inl k))

def known (v : Data I j → ℝ) (i : I) (k : J) :=
  if hk : k=j then 0 else v (.inr (.inr (⟨k,hk⟩,i)))

def chart (v : Data I j → ℝ) (z : J × I) :=
  if z.1=j then (v (.inl z.2) - ∑ k, known j v z.2 k * axis j v k)/axis j v j
  else known j v z.2 z.1

theorem free_size (h : r + size J ≤ size I) :
    r + size (Free I j) ≤ size (J × I) := by
  have hj : Fintype.card {k : J // k ≠ j}+1 = size J := by
    classical
    have hp : 0 < size J := Fintype.card_pos_iff.mpr ⟨j⟩
    rw [show Fintype.card {k : J // k ≠ j} = size J-1 by
      simpa [size] using Fintype.card_subtype_compl (fun k : J => k=j)]
    omega
  rw [show size (Free I j) = size J + Fintype.card {k : J // k ≠ j} * size I by
    simp [Free,size],show size (J × I) = size J * size I by simp [size]]
  nlinarith [congrArg (· * size I) hj]

theorem known_expr (i : I) (k : J) : Expr realOps
    (fun t : Sample ℝ (Data I j) => known j t.2 i k) := by
  by_cases h : k = j
  · simp only [known,dif_pos h]
    exact Expr.const 0
  simp only [known,dif_neg h]
  exact Expr.var _

theorem chart_expr : ExprVec realOps (fun t : Sample ℝ (Data I j) => chart j t.2) := by
  intro z
  by_cases h : z.1 = j
  · simp only [chart,if_pos h]
    exact ((Expr.var _).sub (Expr.sum _ fun k => (known_expr j _ k).mul
      (Expr.var _))).div (Expr.var _)
  simp only [chart,if_neg h]
  exact known_expr _ _ _

def witness (B : J × I → ℝ) (x : J → ℝ) : Data I j → ℝ :=
  Sum.elim (matrix (Function.curry B) ι x)
    (Sum.elim x (fun z => B (z.1.val,z.2)))

theorem retrieve (B : J × I → ℝ) (x : J → ℝ) (hx : x j ≠ 0) :
    chart j (witness j B x) = B := by
  ext ⟨k,i⟩
  by_cases h : k = j
  · subst k
    simp only [chart,if_true]
    apply (div_eq_iff hx).mpr
    have he : ∑ k, known j (witness j B x) i k * axis j (witness j B x) k =
        ∑ k ∈ Finset.univ.erase j, B (k,i)*x k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      rw [show known j (witness j B x) i j = 0 by simp [known],zero_mul,zero_add]
      apply Finset.sum_congr rfl
      intro k hk
      rw [known,dif_neg (Finset.mem_erase.mp hk).1]
      rfl
    rw [he,sub_eq_iff_eq_add]
    exact (Finset.add_sum_erase _ (fun k => B (k,i)*x k) (Finset.mem_univ j)).symm
  simp [chart,h,known,witness]

end Dimension

end MatrixComplexity.LimitedRandomness
