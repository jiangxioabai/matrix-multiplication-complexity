import MatrixComplexityLean.SeedPriceTweak
import MatrixComplexityLean.SeedPriceGateFreedom

/-! # A pointwise bound on the number of sensitive coordinates -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Accounting
open Deck Geometry
variable {u : XY p d q → ℝ} {b : Bill} {U : Set (XYZ p d q → ℝ)}
  {out : (XYZ p d q → ℝ) → Bill}
local notation "ι" => RingHom.id ℝ

def flags (u : XY p d q → ℝ) (E : Set (XYZ p d q → ℝ)) :=
  Finset.univ.filter fun i => graphPoint u ∈ E ∧ ¬∀ᶠ n in atTop, tweak u i n ∈ E

def Charged (u : XY p d q → ℝ) (E : Set (XYZ p d q → ℝ)) (b : Bill) :=
  ((flags u E).Nonempty → d ≤ b.gates) ∧
    2*d*(flags u E).card ≤ (2*d+1)*b.work

theorem flags_subset {E F : Set (XYZ p d q → ℝ)} (h : E ⊆ F) (hu : graphPoint u ∈ E) :
    flags u F ⊆ flags u E := by
  intro i hi
  have hh := (Finset.mem_filter.mp hi).2.2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,fun hx =>
    hh (hx.mono fun _ h₀ => h h₀)⟩

theorem Charged.more {E F : Set (XYZ p d q → ℝ)}
    (h : Charged u E b) (he : E ⊆ F) (hu : graphPoint u ∈ E) :
    Charged u F b :=
  ⟨fun hh => h.1 (hh.mono (flags_subset he hu)),
    (Nat.mul_le_mul_left _ (Finset.card_le_card (flags_subset he hu))).trans h.2⟩

theorem flags_empty {E : Set (XYZ p d q → ℝ)} (h : graphPoint u ∉ E) : flags u E = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hh => h (Finset.mem_filter.mp hh).2.1

theorem leaf (top : Link.NoRetraction) (h : Transcript (realRules false) U b) :
    ∀ᵐ u : XY p d q → ℝ, Charged u U b := by
  obtain ⟨C,hc,_,hu⟩ := groups (Classical.choose_spec h)
  filter_upwards [free_ae top,easy top h,h.generic real_smooth] with u hh he hv
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨ha,hf⟩ := (Finset.mem_filter.mp hi).2
    exact le_of_not_gt fun ht => hf ((near u i).eventually (he ha ht))
  have hs : flags u U ⊆ covered d C := by
    intro i hi
    obtain ⟨ha,hf⟩ := (Finset.mem_filter.mp hi).2
    exact Classical.byContradiction fun hn => hf (unaffected hh hu (hv ha) i hn)
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card hs)).trans
    ((large_bound C d).trans (Nat.mul_le_mul_left _ hc))

def yes (out : (XYZ p d q → ℝ) → Bill) := {x | (out x).accept = true}

theorem charged_tree {P : Bank ℝ (XYZ p d q)} (top : Link.NoRetraction)
    (h : Tree (realRules false) out U P m n) (hh : History (realRules false) U P m n) :
    ∀ᵐ u, graphPoint u ∈ U → graphPoint u ∈ yes out →
      Charged u (yes out) (out (graphPoint u)) := by
  induction h with
  | @leaf U P m n b he =>
    have ht : Transcript (realRules false) U ⟨b,m,n⟩ := ⟨P,hh⟩
    filter_upwards [leaf top ht] with x hx hu hy
    change (out (graphPoint x)).accept = true at hy
    rw [he _ hu] at hy ⊢
    exact hx.more (fun y hv => by change (out y).accept=true; rw [he _ hv]; exact hy) hu
  | step st _ ih => exact ih (hh.step st)
  | @compare U P m n f g hf hg _ _ _ hl he hr =>
    filter_upwards [hl (hh.test hf hg (Or.inr (Or.inl rfl))),
      he (hh.test hf hg (Or.inl rfl)),hr (hh.test hf hg (Or.inr (Or.inr rfl)))]
      with x h1 h2 h3 hx
    rcases either (realRules false) (f (graphPoint x)-g (graphPoint x)) with h|h|h
    · exact h1 ⟨hx,h⟩
    · exact h2 ⟨hx,h⟩
    exact h3 ⟨hx,h⟩

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
