import MatrixComplexityLean.SeedPencilRoot

/-! # The traceless part of a singular two by two family lies in a line -/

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

variable (N : W →ₗ[ℝ] End2)

def tracePart : Module.Dual ℝ W where
  toFun w := tr (N w)
  map_add' x y := by simp [tr]; ring
  map_smul' c x := by simp [tr]; ring

def entry (i j : Fin 2) : Module.Dual ℝ W where
  toFun w := N w (basisV ℝ j) i
  map_add' x y := by simp
  map_smul' c x := by simp

theorem basis₀ : basisV ℝ (0:Fin 2) = duo 1 0 := by apply two_ext <;> simp [basisV]
theorem basis₁ : basisV ℝ (1:Fin 2) = duo 0 1 := by apply two_ext <;> simp [basisV]

theorem nil_diag {A : End2} (hd : det A = 0) (ht : tr A = 0)
    (h1 : A (duo 0 1) 0 = 0) : A (duo 1 0) 0 = 0 ∧ A (duo 0 1) 1 = 0 := by
  rw [det,h1,mul_zero,sub_zero] at hd
  rw [tr] at ht
  rcases mul_eq_zero.mp hd with h|h <;> constructor <;> linarith

theorem nil_zero {A : End2} (hd : det A = 0) (ht : tr A = 0)
    (h1 : A (duo 0 1) 0 = 0) (h2 : A (duo 1 0) 1 = 0) : A = 0 := by
  obtain ⟨h3,h4⟩ := nil_diag hd ht h1
  apply LinearMap.ext
  intro x
  apply two_ext <;> rw [expand] <;> simp [h1,h2,h3,h4]

theorem nil_line (hd : ∀ x, det (N x) = 0) :
    ∃ r : Module.Dual ℝ W, ∀ w, tracePart N w=0 → r w=0 → N w=0 := by
  by_cases h : ∃ v, N v (duo 0 1) 0 ≠ 0
  · obtain ⟨v,hv⟩ := h
    refine ⟨entry N 0 1,fun w hw h' => ?_⟩
    change N w (basisV ℝ 1) 0 = 0 at h'
    rw [basis₁] at h'
    apply nil_zero (hd w) hw h'
    obtain ⟨h1,h2⟩ := nil_diag (hd w) hw h'
    have hh := hd (v+w)
    have hg := hd v
    simp only [det,map_add,LinearMap.add_apply,Pi.add_apply,h1,h2,h',add_zero] at hh hg
    apply mul_right_cancel₀ hv
    linear_combination hg - hh
  push Not at h
  refine ⟨entry N 1 0,fun w hw h' => nil_zero (hd w) hw (h w) ?_⟩
  change N w (basisV ℝ 0) 1 = 0 at h'
  rwa [basis₀] at h'

theorem nil_normal (hd : ∀ x, det (N x) = 0) :
    (∀ w, tracePart N w=0 → N w=0) ∨
    ∃ v : W, tracePart N v=0 ∧ N v ≠ 0 ∧
      ∃ r : Module.Dual ℝ W, ∀ w, tracePart N w=0 → N w=r w • N v := by
  by_cases h : ∀ w, tracePart N w=0 → N w=0
  · exact Or.inl h
  push Not at h
  obtain ⟨v,hv,hg⟩ := h
  obtain ⟨r,hr⟩ := nil_line N hd
  have hn : r v ≠ 0 := fun he => hg (hr _ hv he)
  let l := (r v)⁻¹ • r
  refine Or.inr ⟨v,hv,hg,l,fun w hw => ?_⟩
  have e : N (w-l w • v)=0 := by
    apply hr
    · simp [hw,hv]
    · simp [l,← mul_assoc,inv_mul_cancel_left₀ hn,mul_comm (r v)⁻¹,mul_assoc,hn]
  rwa [map_sub,map_smul,sub_eq_zero] at e

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
