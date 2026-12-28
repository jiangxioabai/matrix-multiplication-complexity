import MatrixComplexityLean.SeedPairing

/-! # Two-dimensional linear algebra for a nonzero conormal minor -/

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

abbrev V2 := Fin 2 → ℝ
abbrev End2 := MapV ℝ (Fin 2) (Fin 2)
def duo (a b : ℝ) : V2 := ![a,b]

@[simp] theorem duo_zero (a b : ℝ) : duo a b 0 = a := rfl
@[simp] theorem duo_one (a b : ℝ) : duo a b 1 = b := rfl

def tr (H : End2) := H (duo 1 0) 0 + H (duo 0 1) 1
def det (H : End2) :=
  H (duo 1 0) 0 * H (duo 0 1) 1 - H (duo 1 0) 1 * H (duo 0 1) 0
def cof (H : End2) : End2 := tr H • LinearMap.id - H
def solve (H : End2) : End2 := (det H)⁻¹ • cof H

theorem two_ext {x y : V2} (h : x 0 = y 0) (g : x 1 = y 1) : x=y := by
  funext i; fin_cases i
  · exact h
  · exact g

theorem expand (H : End2) (v : V2) (i : Fin 2) :
    H v i = v 0 * H (duo 1 0) i + v 1 * H (duo 0 1) i := by
  conv_lhs => rw [show v = v 0 • duo 1 0 + v 1 • duo 0 1 from two_ext (by simp) (by simp)]
  simp

theorem dp_two (x y : V2) : dp x y = x 0*y 0 + x 1*y 1 := Fin.sum_univ_two _

theorem char_eq (H : End2) (x : V2) : H (cof H x) = det H • x := by
  funext i
  rw [expand,cof,det,tr]
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,expand H x]
  fin_cases i <;> simp <;> ring

theorem solves {H : End2} (h : det H ≠ 0) (x : V2) : H (solve H x) = x := by
  rw [solve,LinearMap.smul_apply,map_smul,char_eq,inv_smul_smul₀ h]

theorem solved {H : End2} (h : det H ≠ 0) (x : V2) : solve H (H x) = x := by
  have hh : cof H (H x) = H (cof H x) := by simp [cof]
  rw [solve,LinearMap.smul_apply,hh,char_eq,inv_smul_smul₀ h]

theorem adj_solves {H : End2} (h : det H ≠ 0) (x : V2) :
    adj H (adj (solve H) x) = x := by
  apply ext_dp
  intro v
  rw [dp_comm,← adj_spec,← adj_spec,solved h,dp_comm]

theorem det_line (H : End2) (t : ℝ) :
    det (LinearMap.id + t • H) = 1 + t * tr H + t^2 * det H := by simp [det,tr]; ring

theorem cof_line (H : End2) (t : ℝ) :
    cof (LinearMap.id + t • H) = LinearMap.id + t • cof H := by
  apply LinearMap.ext
  intro x
  funext i
  simp [cof,tr]
  ring

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
