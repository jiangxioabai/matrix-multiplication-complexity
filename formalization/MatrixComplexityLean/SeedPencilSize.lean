import MatrixComplexityLean.SeedCrossTerm

/-! # Two measurements suffice after fixing one family of operands -/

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

def limitedPair {Z : Type} [AddCommGroup Z] [Module ℝ Z] (M : W →ₗ[ℝ] Z) :=
  ∃ a b : Module.Dual ℝ W, (∀ w, P w=0 → a w=0 → b w=0 → M w=0) ∨
    (∀ w, R w=0 → a w=0 → b w=0 → M w=0)

theorem pencil_small (hd : 0 < d) (h : Indep P R) (v : W)
    (hv : H v = LinearMap.id) (hp : P v = 0) (hr : R v = 0)
    (S : Simple W I) (hs : ∀ i, S.h i v ≠ 0)
    (he : ∀ x, ∀ᶠ t in 𝓝 (0:ℝ),
      S.value (v+t • x) = bil P R (solve (H (v+t • x))) (v+t • x) (v+t • x)) :
    limitedPair P R H := by
  obtain ⟨l,hl,hb⟩ := pencil_root P R H hd h v hv hp hr S hs he
  let N := remainder H l
  have hn (w) (ha : l w=0) (hg : N w=0) : H w=0 := by
    simpa [N,remainder,ha] using hg
  rcases nil_normal N hl with hg|⟨u,hu,hu',r,hg⟩
  · exact ⟨l,tracePart N,Or.inl fun w _ ha ht => hn w ha (hg w ht)⟩
  have hh (w) (ht : tracePart N w=0) : bil P R (N u) w w=0 := by
    by_cases hw : r w=0
    · have hz : N w=0 := by rw [hg w ht,hw,zero_smul]
      apply (bil_quad P R (N u)).persists u w
      refine Eventually.of_forall fun t => ?_
      have hf : tracePart N (u+t • w)=0 := by simp [hu,ht]
      have hx : N (u+t • w) = N u := by simp [hz]
      exact hx ▸ (show bil P R (N (u+t • w)) (u+t • w) (u+t • w) = 0 from hb _ hf)
    have hx : bil P R (N w) w w=0 := hb w ht
    rw [hg w ht] at hx
    have hy := bil_scale P R (N u) w w (r w) 1 1
    simp only [one_smul,mul_one,hx] at hy
    exact (mul_eq_zero.mp hy.symm).resolve_left hw
  have hz (w) (ht : tracePart N w=0) (ha : l w=0) (hr : r w=0) : H w=0 := by
    apply hn _ ha
    rw [hg w ht,hr,zero_smul]
  refine ⟨l,r,?_⟩
  exact (bil_kernel P R hd h hu' _ hh).imp
    (fun e w hw => hz w (e w hw)) (fun e w hw => hz w (e w hw))

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
