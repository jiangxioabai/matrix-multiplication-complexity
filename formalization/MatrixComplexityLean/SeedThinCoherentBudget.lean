import MatrixComplexityLean.SeedThinTotal

/-! # Selecting a common family as both exponent losses tend to zero -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Thin
open Construction
open DeltaRule.RectangularRankPowerProgram Rates Real
variable {T A B D H V U Z X Y G K E W S J : ℝ} {f g h l v s : ℕ → ℕ}
    {e : ℕ → Setup} {C : Core}

theorem side_mul (hf : NatUpper f (X+ε)) (he : ε < δ) :
    ∀ᶠ n in atTop, f n ≤ side δ n * side X n := by
  filter_upwards [eventually_le_rpow_of_admissible hf (sub_pos.mpr he),
    eventually_gt_atTop (0:ℕ)] with n hn hp
  have hp' : (0:ℝ) < n := by exact_mod_cast hp
  rw [show X+ε+(δ-ε) = δ+X by ring,Real.rpow_add hp'] at hn
  exact_mod_cast hn.trans (mul_le_mul (side_ge _ _) (side_ge _ _)
    (by positivity) (by positivity))

def Close (P : ℕ → ℕ → ℕ → Prop) (X Y : ℝ) :=
  ∃ f g : ℕ → ℕ, NatUpper f X ∧ NatUpper (fun n => g n+2) Y ∧
    ∀ᶠ n in atTop, P n (f n) (g n)

theorem diagonal {P : ℕ → ℕ → ℕ → Prop} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → Close P (X+15*ε) (Y+15*ε)) :
    Close P X Y := by
  let ok (n k : ℕ) := ∃ a b, P n a b ∧ a ≤ k*side X n ∧ b+2 ≤ k*side Y n
  have good (δ : ℝ) (hd : 0 < δ) : ∀ᶠ n in atTop, ok n (side δ n) := by
    let ε := min (δ/30) (1/2)
    have he : 15*ε < δ := by linarith [min_le_left (δ/30) ((1:ℝ)/2)]
    obtain ⟨f,g,hf,hg,hp⟩ := h ε (by unfold ε; positivity)
      (by linarith [min_le_right (δ/30) ((1:ℝ)/2)])
    filter_upwards [side_mul hf he,side_mul hg he,hp] with n hu hv hw
    exact ⟨_,_,hw,hu,hv⟩
  let k n := if h : ∃ k, ok n k then Nat.find h else 0
  have hk : NatUpper k 0 := by
    intro δ hd
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [good _ (half_pos hd),eventually_le_rpow_of_admissible
      (side_growth (half_pos hd).le).upper (half_pos hd)] with n h₁ h₂
    rw [add_halves] at h₂
    rw [one_mul,zero_add]
    apply le_trans _ h₂
    apply Nat.cast_le.mpr
    have h₃ : ∃ j, ok n j := ⟨_,h₁⟩
    simpa [k,h₃] using Nat.find_min' h₃ h₁
  have ev : ∀ᶠ n in atTop, ∃ j, ok n j := (good 1 zero_lt_one).mono fun n h => ⟨_,h⟩
  have all (n : ℕ) : ∃ a b, (∃ j, ok n j) →
      P n a b ∧ a ≤ k n*side X n ∧ b+2 ≤ k n*side Y n := by
    by_cases hj : ∃ j, ok n j
    · have hh : ok n (k n) := by simpa [k,hj] using Nat.find_spec hj
      obtain ⟨a,b,h⟩ := hh
      exact ⟨a,b,fun _ => h⟩
    exact ⟨0,0,fun h => (hj h).elim⟩
  choose f g hg using all
  exact ⟨f,g,(hk.pre (side_growth hx).upper).reduce (ev.mono fun n hn => (hg n hn).2.1),
    (hk.pre (side_growth hy).upper).reduce (ev.mono fun n hn => (hg n hn).2.2),
    ev.mono fun n hn => (hg n hn).1⟩

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
