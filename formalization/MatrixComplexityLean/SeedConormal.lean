import MatrixComplexityLean.SeedStratum

/-! # Pullbacks of linear measurements and their conormals -/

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

theorem rank_adj (D : MapV K I J) : linearSize (adj D) = linearSize D := by
  have h := adj_rank_bound (adj D)
  rw [adj_adj] at h
  exact le_antisymm h (adj_rank_bound D)

theorem orth_ker (D : MapV K I J) (v : J → K) :
    v ∈ LinearMap.range D ↔ ∀ w, adj D w = 0 → dp v w = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ w h
    rw [adj_spec,h,dp_nil]
  intro h
  obtain ⟨B,hB⟩ := genInv (adj D)
  refine ⟨adj B v,ext_dp fun w => ?_⟩
  have he := h (w - B (adj D w)) (by rw [map_sub,hB,sub_self])
  rw [dp_diff,sub_eq_zero] at he
  rw [adj_spec,dp_comm,← adj_spec,dp_comm]
  exact he.symm

variable (L : MapV ℝ (XYZ p d q) I) (u : XY p d q → ℝ)

def window := L.comp (zz (XY p d q) ℝ (Zed p q))
def slope := L.comp (base (jacobian u))
def pull := adj (slope L u)
def normals := (LinearMap.ker (pull L u)).map (adj (window L))

theorem test_out (e : Zed p q → ℝ) :
    window L e ∈ LinearMap.range (slope L u) ↔ ∀ w ∈ normals L u, dp e w = 0 := by
  rw [orth_ker]
  constructor
  · rintro h _ ⟨w,hw,rfl⟩
    rw [← adj_spec]; exact h w hw
  · intro h w hw
    rw [adj_spec]; exact h _ ⟨w,hw,rfl⟩

theorem variation (x v : XY p d q → ℝ) (t : ℝ) :
    slope L (u+t • x) v = slope L u v + t • window L (prod2 x v) := by
  unfold slope window
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,← map_smul,← map_add]
  congr 1
  funext i
  rcases i with i|i
  · simp [base,merge,zz]
  · change prod2 (u+t • x) v i = prod2 u v i + t * prod2 x v i
    simp only [prod2,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem slope_cont (v : XY p d q → ℝ) : Continuous (fun x => slope L x v) := by
  apply L.continuous_of_finiteDimensional.comp
    (f:=fun x => base (jacobian x) v)
  apply continuous_pi
  rintro (i|i)
  · exact continuous_const
  change Continuous (fun x => prod2 x v i)
  unfold prod2
  fun_prop

theorem pull_cont (v : I → ℝ) : Continuous (fun x => pull L x v) := by
  apply continuous_pi
  intro i
  exact (dotDual v).continuous_of_finiteDimensional.comp (slope_cont L (basisV ℝ i)) |>.congr
    (fun x => dp_comm _ _)

end Geometry

end MatrixComplexity.LimitedRandomness
