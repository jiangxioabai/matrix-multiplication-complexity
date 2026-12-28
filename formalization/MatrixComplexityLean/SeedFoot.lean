import MatrixComplexityLean.SeedCharged

/-! # Total tangent support dimension of a conormal space -/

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

namespace Geometry

variable {U : Set (XY p d q → ℝ)}
variable {W H : SpaceV (Zed p q)} {S T : Finset (Fin d)} {k : Fin d}
  {u v : XY p d q → ℝ} {L : MapV ℝ (XYZ p d q) I}
variable {V : Set (XY p d q → ℝ)}


def grid (W : SpaceV (Zed p q)) (d : ℕ) :
    (Fin d → (cols W × rows W)) →ₗ[ℝ] (XY p d q → ℝ) where
  toFun f := Sum.elim (fun i => (f i.2).1.val i.1) (fun j => (f j.1).2.val j.2)
  map_add' x y := by funext i; cases i <;> rfl
  map_smul' a x := by funext i; cases i <;> rfl

def foot (W : SpaceV (Zed p q)) (d : ℕ) := LinearMap.range (grid W d)

theorem foot_size (W : SpaceV (Zed p q)) (d : ℕ) : widthOf (foot W d) = d*width W := by
  have hi : Function.Injective (grid W d) := by
    intro x y h
    funext k
    exact Prod.ext (Subtype.ext (funext fun i => congrFun h (.inl (i,k))))
      (Subtype.ext (funext fun j => congrFun h (.inr (k,j))))
  rw [widthOf,foot,LinearMap.finrank_range_of_inj hi,Module.finrank_pi_fintype]
  simp [Module.finrank_prod,width,widthOf]

theorem grid_panes (f : Fin d → (cols W × rows W)) :
    grid W d f = ∑ k, pane k ((f k).1.val,(f k).2.val) := by
  funext i
  cases i <;> simp [grid,pane,Finset.sum_apply]

theorem foot_le (hr : ∀ᶠ x in 𝓝 u, linearSize (pull L x) ≤ linearSize (pull L u)) :
    foot (normals L u) d ≤ LinearMap.range (pull L u) := by
  rintro _ ⟨f,rfl⟩
  rw [grid_panes]
  apply Submodule.sum_mem
  intro k _
  have hle : normals L u ≤ sectionSpace L {u} ∅ u :=
    sec_mem (Set.mem_singleton _) (fun _ _ => rfl)
  let a : cols (sectionSpace L {u} ∅ u) := ⟨_,cols_mono hle (f k).1.property⟩
  let b : rows (sectionSpace L {u} ∅ u) := ⟨_,rows_mono hle (f k).2.property⟩
  have he : flatOn L {u} := by rintro _ rfl; exact hr
  rw [← cut_empty]
  exact sec_pane (Finset.notMem_empty k) he a b

theorem normal_width (hr : ∀ᶠ x in 𝓝 u, linearSize (pull L x) ≤ linearSize (pull L u)) :
    d * width (normals L u) ≤ linearSize (pull L u) := by
  rw [← foot_size]
  exact Submodule.finrank_mono (foot_le hr)

end Geometry

end MatrixComplexity.LimitedRandomness
