import MatrixComplexityLean.SeedThinCovered

/-! # Specializing at points that isolate one pair of outer blocks -/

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
variable (L : Layout p a r) (x : Triple p d) (f g : Fin a → ℝ)

def Single (f : X → ℝ) (i : X) := f i ≠ 0 ∧ ∀ j, j ≠ i → f j = 0

variable {f g}
theorem Single.sum [Fintype X] {f : X → ℝ} {i : X} (h : Single f i) (u : X → ℝ) :
    ∑ k, f k*u k = f i*u i :=
  Fintype.sum_eq_single i fun j hj => by rw [h.2 _ hj,zero_mul]

def part (L : Layout p a r) (c : Zed p p → ℝ) (i j : Fin a) (z : Zed r r) :=
  c (L (i,z.1),L (j,z.2))

theorem mix_part (c : Zed p p → ℝ) {i j : Fin a} (hf : Single f i) (hg : Single g j) :
    mix L c f g = (f i*g j) • part L c i j := by
  ext z
  rw [mix,Fintype.sum_eq_single i, Fintype.sum_eq_single j]
  · rfl
  · intro t ht; simp [hg.2 _ ht]
  intro t ht; simp [hf.2 _ ht]

theorem part_true {i j : Fin a} (hf : Single f i) (hg : Single g j)
    (h : Correct (outer L x f g)) : part L (claim x) i j = part L (mul x) i j := by
  change mix L (claim x) f g = mul (outer L x f g) at h
  rw [product_outer,mix_part L _ hf hg,mix_part L _ hf hg] at h
  exact (smul_right_injective _ (mul_ne_zero hf.1 hg.1)) h

theorem all_parts (h : ∀ i j, part L (claim x) i j = part L (mul x) i j) : Correct x := by
  change claim x = mul x
  funext ⟨i,j⟩
  obtain ⟨⟨a,b⟩,rfl⟩ := L.surjective i
  obtain ⟨⟨c,d⟩,rfl⟩ := L.surjective j
  exact congrFun (h a c) (b,d)

theorem part_norm {i j : Fin a} (hf : Single f i) (hg : Single g j)
    (h : normTest (outer L x f g) = 0) :
    dp (part L (claim x) i j) (part L (claim x) i j) =
      dp (part L (mul x) i j) (part L (mul x) i j) := by
  rw [normTest,sub_eq_zero,product_outer] at h
  change dp (mix L (claim x) f g) (mix L (claim x) f g) = _ at h
  rw [mix_part L _ hf hg,mix_part L _ hf hg,dp_scale,dp_scalar,dp_scale,dp_scalar] at h
  have hn := mul_ne_zero hf.1 hg.1
  exact mul_left_cancel₀ hn (mul_left_cancel₀ hn h)

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
