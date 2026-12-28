import MatrixComplexityLean.SeedIdentify
import MatrixComplexityLean.SeedCharged

/-! # From a certification threshold to accepting probability -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Deck
variable [RCLike F] {R : Rules F} [Fintype A] [Fintype I] [Fintype J]
  {c ε : ℝ} {u : XY p d q → F} {x : XYZ p d q → F}

variable {D : Deck A F p d q} {w : Law A}

def threshold (s : ℕ) (ε : ℝ) := ⌊ε*s⌋₊ + 1

def target (p q k : ℕ) := ⌈((p:ℝ)*q)/k⌉₊

theorem target_pos (hp : 0<p) (hq : 0<q) (hk : 0<k) : 0 < target p q k :=
  Nat.ceil_pos.mpr (by positivity)

theorem target_le (hk : 0 < k) : target p q k ≤ m ↔ p*q ≤ k*m := by
  rw [target,Nat.ceil_le,div_le_iff₀ (by positivity),mul_comm (m:ℝ)]
  exact_mod_cast Iff.rfl

theorem threshold_pos (s : ℕ) (ε : ℝ) : 0 < threshold s ε := Nat.succ_pos _

theorem cut [Nonempty A] (hε : 0 ≤ ε) (s : Finset A) :
    ε < (uniform A).mass s ↔ threshold (size A) ε ≤ s.card := by
  rw [Law.equal,lt_div_iff₀ (by positivity),threshold,Nat.succ_le_iff,
    Nat.floor_lt (by positivity)]

def event (D : Deck A F p d q) (u : XY p d q → F) (G : ℕ → Prop) :=
  (accept D (graphPoint u)).filter fun i => G (D i (graphPoint u)).gates

theorem Valid.tail [Nonempty A] (h : Valid R D (uniform A) c ε) (hε : 0 ≤ ε)
    (hs : Smooth R.ops) (hu : Stable R D u)
    (G : ℕ → Prop)
    (cost : ∀ {J : Type} [Fintype J] {M N : J → ℕ} (H : Collection R.ops J p d q N M),
      size J = threshold (size A) ε → Isolates R.ops H u → ∃ i, G (M i)) :
    c-ε ≤ (uniform A).mass (event D u G) := by
  apply Law.gap _ _ (h.complete _ (correct_graph u))
  by_contra! he
  obtain ⟨s,hs',hc⟩ := Finset.exists_subset_card_eq ((cut hε _).mp he)
  have ha : s ⊆ accept D (graphPoint u) := hs'.trans Finset.sdiff_subset
  obtain ⟨N,H,hH⟩ := h.identifies hs hu ha ((cut hε _).mpr hc.ge)
  obtain ⟨i,hi⟩ := cost H (by simp [size,hc]) hH
  exact (Finset.mem_sdiff.mp (hs' i.2)).2 (Finset.mem_filter.mpr ⟨ha i.2,hi⟩)

theorem expected_lower (G : ℕ → Prop) {t : ℝ} (ht : 0 ≤ t)
    (hg : ∀ m, G m → t ≤ m) (he : c-ε ≤ w.mass (event D u G)) :
    (c-ε)*t ≤ w.expected (fun i => (D i (graphPoint u)).gates) := by
  exact (mul_le_mul_of_nonneg_right he ht).trans
    (w.lower _ _ (fun _ => by positivity) (fun i hi => hg _ (Finset.mem_filter.mp hi).2))

end Deck

end Machines

end MatrixComplexity.LimitedRandomness
