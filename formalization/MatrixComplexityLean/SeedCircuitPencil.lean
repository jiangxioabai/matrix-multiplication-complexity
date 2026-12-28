import MatrixComplexityLean.SeedResolution
import MatrixComplexityLean.SeedTwo

/-! # A two by two linear matrix family and its dual product value -/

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

variable {W : Type} [AddCommGroup W] [Module ℝ W]
variable (P R : W →ₗ[ℝ] (Fin d → V2)) (H : W →ₗ[ℝ] End2)

def Indep := ∀ x y, ∃ w, P w = x ∧ R w = y
def bil (A : End2) (v w : W) := ∑ k, dp (R v k) (A (P w k))
def mainQuad (x : W) := bil P R LinearMap.id x x

theorem local_char (l : Module.Dual ℝ W) :
    quadratic (fun x => chi (tr (H x)) (det (H x)) (l x)) := by
  intro x y
  refine ⟨chi (tr (H (x+y))) (det (H (x+y))) (l (x+y)) -
    chi (tr (H x)) (det (H x)) (l x) - chi (tr (H y)) (det (H y)) (l y),?_⟩
  intro t
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,chi,tr,det]
  ring

theorem main_quad : quadratic (mainQuad P R) := by
  intro x y
  refine ⟨bil P R LinearMap.id x y + bil P R LinearMap.id y x,fun t => ?_⟩
  simp only [mainQuad,bil,map_add,map_smul,Pi.add_apply,Pi.smul_apply,LinearMap.id_apply,
    dp_two,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem main_witness (hd : 0 < d) (h : Indep P R) : ∃ x, mainQuad P R x ≠ 0 := by
  obtain ⟨x,hx,hy⟩ := h (fun _ => duo 1 0) (fun _ => duo 1 0)
  exact ⟨x,by simp [mainQuad,bil,hx,hy,dp_two,hd.ne']⟩

theorem bil_scale (A : End2) (x y : W) (a b c : ℝ) :
    bil P R (a • A) (b • x) (c • y) = a*b*c*bil P R A x y := by
  simp only [bil,map_smul,Pi.smul_apply,LinearMap.smul_apply,dp_two,
    smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dual_value (v : W) (hv : H v = LinearMap.id) (hp : P v = 0) (hr : R v = 0)
    (w : W) (t : ℝ) :
    bil P R (solve (H (v+t • w))) (v+t • w) (v+t • w) =
      t^2*((mainQuad P R w + t*bil P R (cof (H w)) w w)/(1+t*tr (H w)+t^2*det (H w))) := by
  rw [map_add,map_smul,hv,solve,det_line,cof_line]
  simp only [mainQuad,bil,map_add,map_smul,hp,hr,Pi.zero_apply,zero_add,Pi.smul_apply,
    LinearMap.smul_apply,LinearMap.add_apply,LinearMap.id_apply,
    Pi.add_apply,dp_two,smul_eq_mul,div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
