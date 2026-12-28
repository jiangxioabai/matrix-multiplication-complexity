import MatrixComplexityLean.SeedCutRecords

/-! # Lifting a vector in the kernel of the cut records -/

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

namespace Singular

open Geometry

open Straight
variable {T : Type} [Fintype T] (S : Straight ℝ I T m)
local notation "ι" => RingHom.id ℝ

variable (A : Finset (Fin m))

theorem loose_zero (x : Fin m → ℝ) (i : Fin m) (hi : i ∈ A) :
    loose A I x (.inr i)=0 := by simp [loose,merge,hi]

theorem cut_zero (x) : records S A x=0 ↔ ∃ z, Inputs I m ℝ z=x ∧
    (∀ i ∈ A, z (.inr i)=0) ∧ quiet S A z := by
  let a := bare I m ℝ x
  let B := inactive S A
  change tagged S A a - B (undo S A (tagged S A a)) = 0 ↔ _
  constructor
  · intro h
    refine ⟨a-loose A I (undo S A (tagged S A a)),?_,?_,?_⟩
    · funext i
      exact sub_zero _
    · intro i hi
      rw [Pi.sub_apply,loose_zero _ _ _ hi,sub_zero]; rfl
    rw [← tag_zero,map_sub]
    exact h
  rintro ⟨z,hx,ha,hq⟩
  let w := fun i => -z (.inr i)
  have he : a-loose A I w=z := by
    funext i
    cases i with
    | inl i =>
      change x i - 0 = _
      rw [sub_zero]
      exact (congrFun hx i).symm
    | inr i =>
      by_cases h : i ∈ A
      · simp [loose,merge,h,a,bare,ha i h]
      · simp [loose,merge,h,a,bare,w]
  have hh := (tag_zero S A _).mpr hq
  rw [← he,map_sub,sub_eq_zero] at hh
  change tagged S A a=B w at hh
  rw [hh,sub_eq_zero]
  exact ((Classical.choose_spec (genInv (inactive S A))) w).symm

end Singular

end MatrixComplexity.LimitedRandomness
