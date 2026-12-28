import MatrixComplexityLean.SeedFirstCosts

/-! # The necessary weighted and uniform seed criteria up to the endpoint -/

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

def Criterion (w : Law A) (c ε : ℝ) (t : ℕ) :=
  ∃ s, c ≤ w.mass s ∧ ∀ r ⊆ s, r.card < t → w.mass r ≤ ε

def AcceptBudget (D : Deck A F p d q) (m : ℕ) :=
  ∀ x, Correct x → ∀ i ∈ accept D x, (D i x).gates ≤ m

def Budget (D : Deck A F p d q) (m : ℕ) :=
  ∀ i x, (D i x).gates ≤ m

theorem Budget.accepted (h : Budget D m) : AcceptBudget D m :=
  fun x _ i _ => h i x

theorem needs (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) (hm : m ≤ 2*d)
    {R : Rules ℝ} (hr : R.ops = realOps)
    {D : Deck A ℝ p d q} (h : Valid R D w c ε) (hb : AcceptBudget D m) :
    Criterion w c ε (target p q (rateAt d m)) := by
  have hs : Smooth R.ops := hr.symm ▸ real_smooth
  obtain ⟨u,hu⟩ := (h.generic hs).exists
  refine ⟨_,h.complete _ (correct_graph u),?_⟩
  intro r hr' h0
  by_contra! hw
  obtain ⟨N,H,hH⟩ := h.identifies hs hu hr' hw
  rw [hr] at hH
  have hi := small_bound (H:=H) hardy top hp hd hq hm
    (fun i => hb _ (correct_graph u) i (hr' i.2)) hH
  exact (not_le.mpr h0) (by simpa [size] using hi)

theorem criterion_uniform [Nonempty A] (hε : 0 ≤ ε) (hc : ε < c) (hc' : c ≤ 1) (t : ℕ) :
    Criterion (uniform A) c ε t ↔ t ≤ threshold (size A) ε := by
  constructor
  · rintro ⟨s,hs,he⟩
    obtain ⟨r,hr,ht⟩ := Finset.exists_subset_card_eq ((cut hε s).mp (hc.trans_le hs))
    by_contra! h
    exact (not_le.mpr ((cut hε _).mpr ht.ge)) (he r hr (ht.trans_lt h))
  intro ht
  refine ⟨Finset.univ,by simpa using hc',?_⟩
  intro r _ hr
  exact le_of_not_gt (fun h => (not_le.mpr hr) (ht.trans ((cut hε _).mp h)))

theorem below (hm : m < 2*d) : target p q (rateAt d m) = p*q := by
  simp [rateAt,hm.ne,target,← Nat.cast_mul]

theorem endpoint : target p q (rateAt d (2*d)) = ⌈(p:ℝ)*q/2⌉₊ := by
  simp [rateAt,target]

end Deck

end Machines

end MatrixComplexity.LimitedRandomness
