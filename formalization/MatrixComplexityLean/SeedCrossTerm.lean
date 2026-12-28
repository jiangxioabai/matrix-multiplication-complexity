import MatrixComplexityLean.SeedNil

/-! # When a bilinear form vanishes on a hyperplane -/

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

theorem bil_first (A : End2) (v x y : W) :
    bil P R A (v+x) y = bil P R A v y + bil P R A x y := by
  simp only [bil,map_add,Pi.add_apply,dp_two,add_mul,Finset.sum_add_distrib]; ring
theorem bil_second (A : End2) (v x y : W) :
    bil P R A x (v+y) = bil P R A x v + bil P R A x y := by
  simp only [bil,map_add,Pi.add_apply,dp_two,mul_add,Finset.sum_add_distrib]; ring

theorem bil_quad (A : End2) : quadratic (fun x => bil P R A x x) := by
  intro x y
  refine ⟨bil P R A x y + bil P R A y x,fun t => ?_⟩
  simp only [bil,map_add,map_smul,Pi.add_apply,Pi.smul_apply,LinearMap.id_apply,
    dp_two,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem bil_pair (hd : 0 < d) (h : Indep P R) {A : End2} (ha : A ≠ 0) :
    ∃ x y, P x = 0 ∧ R y = 0 ∧ bil P R A x y ≠ 0 := by
  obtain ⟨v,i,hv⟩ : ∃ v i, A v i ≠ 0 := by
    by_contra! h0
    exact ha (LinearMap.ext fun x => funext fun j => h0 x j)
  obtain ⟨x,hx,hr⟩ := h 0 (fun _ => basisV ℝ i)
  obtain ⟨y,hp,hy⟩ := h (fun _ => v) 0
  exact ⟨x,y,hx,hy,by simp [bil,hp,hr,hv,hd.ne']⟩

theorem bil_on (A : End2) (l : Module.Dual ℝ W)
    (h : ∀ z, l z = 0 → bil P R A z z = 0)
    (x y : W) (hx : P x = 0) (hy : R y = 0) (he : l x ≠ 0) (hf : l y ≠ 0) :
    bil P R A x y = 0 := by
  have hh := h (l y • x-l x • y) (by simp [mul_comm])
  have hu : bil P R A (l y • x-l x • y) (l y • x-l x • y) =
      -(l y*l x)*bil P R A x y := by
    simp only [bil,map_sub,map_smul,hx,hy,smul_zero,sub_zero,zero_sub,map_neg,
      Pi.smul_apply,Pi.neg_apply,dp_two,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact (mul_eq_zero.mp (hu.symm.trans hh)).resolve_left (neg_ne_zero.mpr (mul_ne_zero hf he))

theorem bil_kernel (hd : 0 < d) (h : Indep P R) {A : End2} (ha : A ≠ 0)
    (l : Module.Dual ℝ W) (hh : ∀ z, l z = 0 → bil P R A z z = 0) :
    (∀ x, P x=0 → l x=0) ∨ (∀ y, R y=0 → l y=0) := by
  by_contra! he
  obtain ⟨⟨v,hv,hv'⟩,⟨w,hw,hw'⟩⟩ := he
  obtain ⟨x,y,hx,hy,h₀⟩ := bil_pair P R hd h ha
  have hl (x) (hx : P x = 0) (hl : l x ≠ 0) : bil P R A x y = 0 := by
    by_cases e : l y = 0
    · have hz := bil_on P R A l hh x (y+w) hx (by simp [hy,hw]) hl (by simp [e,hw'])
      rwa [bil_second,bil_on P R A l hh x w hx hw hl hw',add_zero] at hz
    exact bil_on P R A l hh x y hx hy hl e
  apply h₀
  by_cases e : l x = 0
  · have hz := hl (x+v) (by simp [hx,hv]) (by simp [e,hv'])
    rwa [bil_first,hl v hv hv',add_zero] at hz
  exact hl _ hx e

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
