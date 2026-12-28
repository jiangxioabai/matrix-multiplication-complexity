import MatrixComplexityLean.SeedMidpoint
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Bounding a matrix space by its two support dimensions -/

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

abbrev SpaceV (I : Type) := Submodule ℝ (I → ℝ)
abbrev widthOf {I : Type} (U : SpaceV I) := Module.finrank ℝ U

variable {W H : SpaceV (Zed p q)}


def col (j : Fin q) : MapV ℝ (Zed p q) (Fin p) :=
  dropTo LinearMap.id (fun i => (i,j))
def row (i : Fin p) : MapV ℝ (Zed p q) (Fin q) :=
  dropTo LinearMap.id (fun j => (i,j))

def cols (W : SpaceV (Zed p q)) := ⨆ j : Fin q, W.map (col j)
def rows (W : SpaceV (Zed p q)) := ⨆ i : Fin p, W.map (row i)
def width (W : SpaceV (Zed p q)) := widthOf (cols W) + widthOf (rows W)

theorem col_mem {M : Zed p q → ℝ} (h : M ∈ W) (j : Fin q) : col j M ∈ cols W :=
  (le_iSup (fun j => W.map (col j)) j : W.map (col j) ≤ cols W) ⟨M,h,rfl⟩

theorem row_mem {M : Zed p q → ℝ} (h : M ∈ W) (i : Fin p) : row i M ∈ rows W :=
  (le_iSup (fun i => W.map (row i)) i : W.map (row i) ≤ rows W) ⟨M,h,rfl⟩

theorem cols_le {U} (h : ∀ M ∈ W, ∀ j, col j M ∈ U) : cols W ≤ U := by
  refine iSup_le fun j => ?_
  rintro _ ⟨M,hM,rfl⟩; exact h M hM j

theorem rows_le {V} (h : ∀ M ∈ W, ∀ i, row i M ∈ V) : rows W ≤ V := by
  refine iSup_le fun i => ?_
  rintro _ ⟨M,hM,rfl⟩; exact h M hM i

theorem cols_mono (h : W ≤ H) : cols W ≤ cols H := cols_le fun _ hm => col_mem (h hm)
theorem rows_mono (h : W ≤ H) : rows W ≤ rows H := rows_le fun _ hm => row_mem (h hm)
theorem width_mono (h : W ≤ H) : width W ≤ width H :=
  Nat.add_le_add (Submodule.finrank_mono (cols_mono h)) (Submodule.finrank_mono (rows_mono h))

theorem width_eq (h : W ≤ H) (he : width H ≤ width W) :
    cols W = cols H ∧ rows W = rows H := by
  have hc := Submodule.finrank_mono (cols_mono h)
  have hr := Submodule.finrank_mono (rows_mono h)
  simp only [width,widthOf] at he
  exact ⟨Submodule.eq_of_le_of_finrank_le (cols_mono h) (by omega),
    Submodule.eq_of_le_of_finrank_le (rows_mono h) (by omega)⟩

def action (W : SpaceV (Zed p q)) : W →ₗ[ℝ] (rows W →ₗ[ℝ] cols W) where
  toFun M := {
    toFun := fun v => ⟨∑ j, v.val j • col j M.val,Submodule.sum_mem _ fun j _ =>
      (cols W).smul_mem _ (col_mem M.property j)⟩
    map_add' v w := by ext; simp [add_smul,Finset.sum_add_distrib]
    map_smul' a v := by ext; simp [mul_smul,Finset.smul_sum] }
  map_add' v w := by ext; simp [smul_add,Finset.sum_add_distrib]
  map_smul' a v := by ext; simp [Finset.smul_sum,smul_comm _ a]

theorem area (W : SpaceV (Zed p q)) : widthOf W ≤ widthOf (cols W)*widthOf (rows W) := by
  have hi : Function.Injective (action W) := by
    rw [injective_iff_map_eq_zero]
    intro M hM
    apply Subtype.ext
    funext ⟨i,j⟩
    let v : rows W := ⟨row i M.val,row_mem M.property i⟩
    have he := congrFun (congrArg Subtype.val (LinearMap.congr_fun hM v)) i
    change (∑ k, v.val k • col k M.val) i = 0 at he
    rw [Finset.sum_apply] at he
    have hz : dp v.val v.val = 0 := he
    exact congrFun (Link.definite hz.le) j
  simpa [widthOf,Module.finrank_linearMap,mul_comm] using
    LinearMap.finrank_le_finrank_of_injective hi

end Geometry

end MatrixComplexity.LimitedRandomness
