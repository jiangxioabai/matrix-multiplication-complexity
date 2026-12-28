import MatrixComplexityLean.SeedNormalImage

/-! # One real linear combination detects finitely many unbounded vectors -/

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

variable {L : Lens ℝ K}

theorem bad_scalar {x y : K} (h : ¬L.Limited x ∨ ¬L.Limited y) :
    ∀ᶠ t : ℝ in atTop, ¬L.Limited (x+L.lift t*y) := by
  by_cases ha : ∃ a : ℝ, L.Limited (x+L.lift a*y)
  · obtain ⟨a,ha⟩ := ha
    filter_upwards [eventually_gt_atTop a] with b hb he
    have hn : L.lift (b-a) ≠ 0 := (map_ne_zero_iff L.lift L.lift.injective).mpr
      (sub_ne_zero.mpr hb.ne')
    have ht : L.Limited (L.lift (b-a)*y) := by
      rw [map_sub,sub_mul,show L.lift b*y-L.lift a*y=(x+L.lift b*y)+ -(x+L.lift a*y) by abel]
      exact he.add ha.neg
    have hy : L.Limited y := by
      have h' := (L.near_lift (b-a)⁻¹).limited.mul ht
      rwa [map_inv₀,inv_mul_cancel_left₀ hn] at h'
    have hx : L.Limited x := by simpa using ha.add ((L.near_lift a).limited.mul hy).neg
    exact h.elim (fun e => e hx) (fun e => e hy)
  exact Eventually.of_forall fun b hb => ha ⟨b,hb⟩

theorem weights (x : A → I → K) (h : ∀ j, ∃ i, ¬L.Limited (x j i)) (s : Finset A) :
    ∃ y : I → ℝ, ∀ j ∈ s, ¬L.Limited (dp (x j) (up L y)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨i,hi⟩ := h a
    have ht : ∀ᶠ t : ℝ in atTop, ∀ j ∈ insert a s,
        ¬L.Limited (dp (x j) (up L y) + L.lift t*x j i) := by
      apply (eventually_all_finset _).mpr
      intro j hj
      apply bad_scalar
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact Or.inr hi
      exact Or.inl (hy _ hj)
    obtain ⟨t,ht⟩ := ht.exists
    refine ⟨y+t • basisV ℝ i,fun j hj => ?_⟩
    rw [up_add,up_smul,up_basis,dp_plus,dp_scalar,dp_basis]
    exact ht _ hj

end Singular

end MatrixComplexity.LimitedRandomness
