import MatrixComplexityLean.SeedBlocks

/-! # The projected coordinates detect the entire pullback at saturation -/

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

namespace Double

variable (L : MapV ℝ (XYZ p d q) I) (u : XY p d q → ℝ)
    (E : MapV ℝ (Fin 2) (Fin p)) (F : MapV ℝ (Fin 2) (Fin q))

structure Tight : Prop where
  full : 4*d ≤ linearSize (compacted L u E F)
  bound : linearSize (pull L u) ≤ 4*d
  nearby : ∀ᶠ x in 𝓝 u, linearSize (pull L x) ≤ 4*d

variable {L : MapV ℝ (XYZ p d q) I} {u : XY p d q → ℝ}
    {E : MapV ℝ (Fin 2) (Fin p)} {F : MapV ℝ (Fin 2) (Fin q)}

theorem tight_near (h : Indep (rowsP L u E) (colsR L u F))
    (hr : ∀ᶠ x in 𝓝 u, linearSize (pull L x) ≤ 4*d) :
    ∀ᶠ x in 𝓝 u, Tight L x E F := by
  filter_upwards [compact_near L u E F h,hr,eventually_eventually_nhds.mpr hr] with x hx ha hb
  exact ⟨hx,ha,hb⟩

theorem Tight.rank (h : Tight L u E F) : linearSize (pull L u) = 4*d := by
  refine le_antisymm h.bound (h.full.trans (size_ker ?_))
  intro w hw
  rw [compacted,LinearMap.comp_apply,hw,map_zero]

theorem Tight.image (h : Tight L u E F) {M : Zed p q → ℝ} (hm : M ∈ normals L u)
    (x : XY p d q → ℝ) : changeAt x M ∈ LinearMap.range (pull L u) :=
  normal_image L u (by rw [h.rank]; exact h.nearby) hm x

theorem Tight.zero (h : Tight L u E F) {x : XY p d q → ℝ}
    (hx : x ∈ LinearMap.range (pull L u)) (hp : projL E x=0) (hr : projR F x=0) :
    x=0 := by
  let A := pull L u
  let B := compacted L u E F
  have he : LinearMap.ker A ≤ LinearMap.ker B := by
    intro w hw
    change pack E F (A w) = 0
    rw [show A w=0 from hw,map_zero]
  have hh : LinearMap.ker A = LinearMap.ker B := by
    apply Submodule.eq_of_le_of_finrank_le he
    have h1 := A.finrank_range_add_finrank_ker
    have h2 := B.finrank_range_add_finrank_ker
    have h3 : linearSize A ≤ linearSize B := h.bound.trans h.full
    unfold linearSize at h3
    omega
  obtain ⟨w,rfl⟩ := hx
  exact LinearMap.mem_ker.mp ((show w ∈ LinearMap.ker A by
    rw [hh]
    exact (pack_eq E F _).mpr ⟨hp,hr⟩))

theorem Tight.unique (h : Tight L u E F) {x y : XY p d q → ℝ}
    (hx : x ∈ LinearMap.range (pull L u)) (hy : y ∈ LinearMap.range (pull L u))
    (hp : projL E x=projL E y) (hr : projR F x=projR F y) : x=y := by
  apply sub_eq_zero.mp
  apply h.zero ((LinearMap.range _).sub_mem hx hy)
  · rw [map_sub,hp,sub_self]
  · rw [map_sub,hr,sub_self]

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
