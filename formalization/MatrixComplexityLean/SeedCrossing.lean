import MatrixComplexityLean.SeedBand

/-! # Linking the vertical disk with the horizontal slice -/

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

namespace Link

variable {R b c t : ℝ} {x y z g : I → ℝ}

def hori (J : Type) (x : I → ℝ) := Sum.elim x (0 : J → ℝ)
def vert (I : Type) (y : J → ℝ) := Sum.elim (0 : I → ℝ) y

theorem vert_sq (I : Type) (y : J → ℝ) [Fintype I] :
    dp (vert I y) (vert I y) = dp y y := by rw [vert,dp_split,dp_nil,zero_add]

theorem hori_sq (J : Type) (x : I → ℝ) [Fintype J] :
    dp (hori J x) (hori J x) = dp x x := by rw [hori,dp_split,dp_nil,add_zero]

theorem linking (top : NoRetraction) (hR : 0 < R)
    {f : ((I ⊕ J) → ℝ) → ℝ} {a : ℝ}
    (hf : ∀ z ∈ disk (I⊕J) R, AnalyticAt ℝ f z)
    (hc : ∀ x ∈ disk I R, a ≤ f (hori J x))
    (hd : ∀ y ∈ disk J R, f (vert I y) ≤ c)
    (hr : ∀ y ∈ rim J R, f (vert I y) = b) (h : b < a) :
    ∃ z ∈ disk (I⊕J) R, a ≤ f z ∧ f z ≤ c ∧ crit R z (grad f z) := by
  have ht : c ∈ Levels R f (vert I) := by
    refine ⟨vert I,?_,?_,fun _ _ => rfl,hd⟩
    · apply Continuous.continuousOn
      apply continuous_pi
      rintro (i|j)
      · exact continuous_const
      · exact continuous_apply j
    · intro y hy
      change dp (vert I y) (vert I y) ≤ R
      rw [vert_sq]
      exact hy
  have hl : a ∈ lowerBounds (Levels R f (vert I)) := by
    rintro d ⟨g,hg,hm,hb,hu⟩
    let v := fun y j => g y (.inr j)
    have hv : ContinuousOn v (disk J R) :=
      (show Continuous (fun z : (I ⊕ J) → ℝ => fun j => z (.inr j)) by fun_prop).comp_continuousOn hg
    have he : EqOn v id (rim J R) := fun y hy => funext fun j => congrFun (hb hy) (.inr j)
    obtain ⟨y,hy,h0⟩ := crossing top hR hv he
    let x := fun i => g y (.inl i)
    have hx : g y = hori J x := by
      funext i; cases i with
      | inl => rfl
      | inr j => exact congrFun h0 j
    have hy' : dp (g y) (g y) ≤ R := hm hy
    rw [hx,hori_sq] at hy'
    exact (hc x hy').trans (hx ▸ hu y hy)
  have ha := le_csInf (Set.nonempty_of_mem ht) hl
  obtain ⟨z,hz,he,hs⟩ := minimax hR hf (vert I) hr (Set.nonempty_of_mem ht) ⟨a,hl⟩
    (h.trans_le ha)
  exact ⟨z,hz,ha.trans_eq he.symm,he.trans_le (csInf_le ⟨a,hl⟩ ht),hs⟩

end Link

end MatrixComplexity.LimitedRandomness
