import MatrixComplexityLean.SeedThinTerm

/-! # Degree three in the auxiliary rank variables -/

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
open DeltaRule.RectangularRankPowerProgram
variable (L : Layout p a u) (M : Layout d b v) (x : Triple p d)
  (C : RectangularDecomposition a b a r) (h : Fin r → ℝ)

variable [Fintype I] {dl dr dh : I → ℕ} {z : (I → ℝ) → Triple p d}
  {h : (I → ℝ) → Fin r → ℝ}

theorem blend_degree (hh : ∀ k, Degree dh (fun t => h t k)) (f : Fin r → X → ℝ) (i : X) :
    Degree dh (fun t => blend (h t) f i) :=
  Degree.sum Finset.univ (u:=fun k t => h t k * f k i) fun k => (hh k).flip _

theorem Covered.rank_terms (hz : Covered dl dr z) (hh : ∀ k, Degree dh (fun t => h t k))
    (i : Zed u u) :
    Degree ((dh+dl)+(dh+dr)) (fun t =>
      XYprod L M (z t) (blend (h t) C.left) (blend (h t) C.right) i) := by
  apply Degree.sum Finset.univ (u:=fun k t => XL L M (z t) (blend (h t) C.left) i.1 k *
      YR L M (z t) (blend (h t) C.right) k i.2)
  intro k
  apply Degree.mul
  · exact Degree.sum Finset.univ
      (u:=fun w t => blend (h t) C.left w * lhs (z t) (L (w.1,i.1)) (M (w.2,k)))
      fun w => (blend_degree hh C.left w).mul (hz.left _ _)
  exact Degree.sum Finset.univ
    (u:=fun w t => blend (h t) C.right w * rhs (z t) (M (w.1,k)) (L (w.2,i.2)))
    fun w => (blend_degree hh C.right w).mul (hz.right _ _)

theorem Covered.inner (hz : Covered dl dr z) (hh : ∀ k, Degree dh (fun t => h t k)) :
    Degree ((dl+dr)+(dl+dr)+(dh+dh+dh)) (fun t => innerTest L M (z t) C (h t)) := by
  rw [show dl+dr+(dl+dr)+(dh+dh+dh) = dh+(dl+dr)+(dh+dl+(dh+dr)) by ac_rfl]
  let F (i j : Fin a) (q : Zed u u) (t) :=
    blend (h t) C.output (i,j) * part L (errorOf (z t)) i j q *
      XYprod L M (z t) (blend (h t) C.left) (blend (h t) C.right) q
  exact Degree.sum Finset.univ (u:=fun i t => ∑ j, ∑ q, F i j q t)
    fun i => Degree.sum Finset.univ (u:=fun j t => ∑ q, F i j q t)
    fun j => Degree.sum Finset.univ (u:=F i j)
    fun q => ((blend_degree hh C.output (i,j)).mul (hz.err (L (i,q.1),L (j,q.2)))).mul
      (hz.rank_terms L M C hh q)

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
