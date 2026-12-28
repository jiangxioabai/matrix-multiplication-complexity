import MatrixComplexityLean.SeedThinBlocks

/-! # Degree accounting through a sequence of outer encodings -/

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
variable [Fintype I] {d₁ d₂ e₁ e₂ : I → ℕ} {z : (I → ℝ) → Triple p d}
  {f g : (I → ℝ) → Fin a → ℝ}

structure Covered (d₁ d₂ : I → ℕ) (z : (I → ℝ) → Triple p d) : Prop where
  left : ∀ i k, Degree d₁ (fun t => lhs (z t) i k)
  right : ∀ k j, Degree d₂ (fun t => rhs (z t) k j)
  out : ∀ i, Degree (d₁+d₂) (fun t => claim (z t) i)

theorem Covered.fixed (x : Triple p d) : Covered (I:=I) 0 0 (fun _ => x) :=
  ⟨fun _ _ => Degree.const _,fun _ _ => Degree.const _,fun _ => Degree.const _⟩

theorem Covered.true_value (h : Covered d₁ d₂ z) (i : Zed p p) :
    Degree (d₁+d₂) (fun t => mul (z t) i) :=
  Degree.sum (u:=fun k t => lhs (z t) i.1 k * rhs (z t) k i.2)
    Finset.univ fun k => (h.left i.1 k).mul (h.right k i.2)

theorem Covered.err (h : Covered d₁ d₂ z) (i : Zed p p) :
    Degree (d₁+d₂) (fun t => errorOf (z t) i) := (h.out i).sub (h.true_value i)

theorem Covered.outer (h : Covered d₁ d₂ z) (L : Layout p a r)
    (hf : ∀ i, Degree e₁ (fun t => f t i)) (hg : ∀ j, Degree e₂ (fun t => g t j)) :
    Covered (e₁+d₁) (e₂+d₂) (fun t => Thin.outer L (z t) (f t) (g t)) where
  left i k := Degree.sum Finset.univ (u:=fun l t => f t l * lhs (z t) (L (l,i)) k)
    fun l => (hf l).mul (h.left _ _)
  right k j := Degree.sum Finset.univ (u:=fun l t => g t l * rhs (z t) k (L (l,j)))
    fun l => (hg l).mul (h.right _ _)
  out i := by
    rw [add_add_add_comm]
    exact Degree.sum Finset.univ (u:=fun j t => ∑ k, (f t j*g t k)*claim (z t) (L (j,i.1),L (k,i.2)))
      fun j => Degree.sum Finset.univ (u:=fun k t => (f t j*g t k)*claim (z t) (L (j,i.1),L (k,i.2)))
        fun k => ((hf j).mul (hg k)).mul (h.out _)

def normTest (x : Triple p d) := dp (claim x) (claim x) - dp (mul x) (mul x)

theorem Covered.norm (h : Covered d₁ d₂ z) :
    Degree ((d₁+d₂)+(d₁+d₂)) (fun t => normTest (z t)) :=
  (Degree.sum Finset.univ (u:=fun i t => claim (z t) i * claim (z t) i)
    (fun i => (h.out i).mul (h.out i))).sub
  (Degree.sum Finset.univ (u:=fun i t => mul (z t) i * mul (z t) i)
    (fun i => (h.true_value i).mul (h.true_value i)))

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
