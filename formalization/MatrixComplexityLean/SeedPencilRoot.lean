import MatrixComplexityLean.SeedCircuitPencil

/-! # The singular remainder and the repeated-root constraint -/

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

variable (l : Module.Dual ℝ W)

def remainder : W →ₗ[ℝ] End2 := H - l.smulRight LinearMap.id

theorem det_rem (x : W) : det (remainder H l x) = chi (tr (H x)) (det (H x)) (l x) := by
  simp [remainder,chi,tr,det]; ring

theorem tr_rem (x : W) : tr (remainder H l x) = tr (H x) - 2*l x := by
  simp [remainder,tr]; ring

theorem rem_test (x : W) (ht : tr (remainder H l x) = 0) :
    bil P R (remainder H l x) x x = l x * mainQuad P R x - bil P R (cof (H x)) x x := by
  rw [tr_rem,sub_eq_zero] at ht
  simp only [bil,remainder,mainQuad,cof,ht,LinearMap.sub_apply,LinearMap.smulRight_apply,
    LinearMap.smul_apply,LinearMap.id_apply,dp_two,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pencil_root (hd : 0 < d) (h : Indep P R) (v : W)
    (hv : H v = LinearMap.id) (hp : P v = 0) (hr : R v = 0)
    (S : Simple W I) (hs : ∀ i, S.h i v ≠ 0)
    (he : ∀ x, ∀ᶠ t in 𝓝 (0:ℝ),
      S.value (v+t • x) = bil P R (solve (H (v+t • x))) (v+t • x) (v+t • x)) :
    ∃ l : Module.Dual ℝ W, (∀ x, det (remainder H l x) = 0) ∧
      ∀ x, tr (remainder H l x) = 0 → bil P R (remainder H l x) x x = 0 := by
  have hf (x) : resolved (tr (H x)) (det (H x)) (mainQuad P R x)
      (bil P R (cof (H x)) x x) (fun i => S.slopes v i x) := by
    apply S.detect v x hs
    exact (he x).mono fun t ht => ht.trans (dual_value P R H v hv hp hr x t)
  obtain ⟨i,hi⟩ := common_root (mainQuad P R) _ (fun x => tr (H x)) (fun x => det (H x))
    (fun i => S.slopes v i) (main_quad P R) (main_witness P R hd h)
    (fun i => local_char H _) hf
  let g := S.slopes v i
  refine ⟨g,fun x => (det_rem H g x).trans (hi x),?_⟩
  intro x ht
  rw [rem_test P R H g x ht,sub_eq_zero]
  rw [tr_rem,sub_eq_zero] at ht
  have heq : chi (tr (H x)) (det (H x)) (g x)=0 := hi x
  have hb : det (H x) = (g x)^2 := by
    rw [chi,ht] at heq
    linear_combination heq
  exact ((hf x).repeated _ ht hb).symm

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
