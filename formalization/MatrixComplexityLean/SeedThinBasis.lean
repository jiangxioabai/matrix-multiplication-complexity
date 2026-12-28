import MatrixComplexityLean.SeedThinDegree

/-! # Scaled integer Lagrange functions on a product grid -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Thin
open Construction
variable [Fintype I] [Fintype J] (L : J ↪ I) (B : X ↪ (J → Fin r))

def factor (j : Fin r) (x : ℝ) := ∏ i ∈ Finset.univ.erase j, (x + (i.val:ℝ))
def weight (x : I → ℝ) (k : X) := ∏ j, factor (B k j) (x (L j))

theorem factor_zero {i j : Fin r} (h : i ≠ j) : factor j (-(i.val:ℝ)) = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩) (by simp)

theorem factor_live (i : Fin r) : factor i (-(i.val:ℝ)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj he
  exact (Finset.mem_erase.mp hj).1 (Fin.ext (Nat.cast_injective (R:=ℝ)
    (show (j.val:ℝ) = i.val by linarith)))

def pin (a : X) (j : J) : ℝ := -((B a j).val:ℝ)
def Hits (x : I → ℝ) (a : X) := ∀ j, x (L j) = pin B a j

theorem Hits.diagonal {x : I → ℝ} {a : X} (h : Hits L B x a) :
    weight L B x a ≠ 0 ∧ ∀ b, b ≠ a → weight L B x b = 0 := by
  constructor
  · apply Finset.prod_ne_zero_iff.mpr
    intro j _
    rw [h j]
    exact factor_live _
  intro b hb
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (show B a ≠ B b from fun he => hb (B.injective he.symm))
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [h j]
  exact factor_zero hj

def indicator (j : I) (i : I) : ℕ := if i=j then 1 else 0

theorem variable_degree (j : I) : Degree (indicator j) (fun x => x j) := by
  have he : (fun x : I → ℝ => x j) = mon (indicator j) := by
    funext x
    symm
    unfold mon
    rw [Finset.prod_eq_single j]
    · simp [indicator]
    · intro i _ hi; simp [indicator,hi]
    simp
  rw [he]; exact Degree.atom _ le_rfl

def profile (L : J ↪ I) (r : ℕ) := ∑ j, r • indicator (L j)

theorem weight_degree (k : X) : Degree (profile L r) (fun x => weight L B x k) := by
  apply Degree.prod _ (u:=fun j x => factor (B k j) (x (L j)))
  intro j
  have h := Degree.prod (Finset.univ.erase (B k j))
    (u:=fun i x => x (L j)+(i.val:ℝ)) (v:=fun _ => indicator (L j))
    (fun i => (variable_degree (L j)).plus (.const _))
  refine h.mono ?_
  rw [Finset.sum_const]
  intro i
  simp only [Pi.smul_apply,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by simpa using (Finset.card_le_univ (Finset.univ.erase (B k j))))

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
