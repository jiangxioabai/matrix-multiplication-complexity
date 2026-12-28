import MatrixComplexityLean.SeedTailBound

/-! # Isolated common zeros after complexifying real accepting equalities -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Continuation
open Holomorphic Deck
local notation "ι" => RingHom.id ℂ
variable [Fintype A] {D : Deck A ℝ p d q} {u : XY p d q → ℝ} {c : ℝ}

/-- A total representative of the holomorphic germs at real arguments.
Only the restriction near real inputs is used for analytic continuation.
The imaginary cutoff keeps the symbols definable in the real field
with restricted analytic functions and the real exponential. -/
def window : Alphabet ℂ :=
  ⟨fun z => if |z.im| < 4 then Complex.exp z else 0,
    fun z => if 0 < z.re then Complex.log z else 0,True,fun z => 0 < z.re⟩

def embed (x : I → ℝ) := fun i => (x i:ℂ)

/-- The complexified systems are explicit witnesses for the accepting
equalities. Their real zeros locally suffice for acceptance. The nonlinear
counts may even be smaller than the counts on the paths. The graph identities
are identities of germs, and isolation is required only on the common fibre. -/
def At (D : Deck A ℝ p d q) (u : XY p d q → ℝ) (s : Finset A) :=
  ∃ M N : s → ℕ, ∃ H : (i : s) → Straight ℂ (XYZ p d q) (Fin (N i)) (M i),
    (∀ i, M i ≤ gates D u s i) ∧
    (∀ i, ∀ᶠ x in 𝓝 (graphPoint u), (H i).res ι window (embed x) = 0 →
      (D i x).accept = true) ∧
    (∀ᶠ x in 𝓝 (embed u), ∀ i, Chart window (H i) x ∧ (H i).res ι window (graphPoint x)=0) ∧
    ∀ᶠ e in 𝓝 (0 : Zed p q → ℂ), (∀ i, fibre window (H i) (embed u) e = 0) → e = 0

def Isolated (D : Deck A ℝ p d q) (k : ℕ) :=
  ∀ᵐ u : XY p d q → ℝ, ∀ s ⊆ accept D (graphPoint u), s.card = k → At D u s

theorem At.price (hardy : HardyCoordinates window) (ho : LocalOpen)
    (cut : Hyperplane) (inter : Intersection)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q)
    {s : Finset A} (h : At D u s) (hk : 0 < k) (hs : s.card = k) :
    ∃ i : s, ComplexCost p d q k (gates D u s i) := by
  obtain ⟨M,N,H,hM,_,hH,hi⟩ := h
  obtain ⟨a,ha,he⟩ := Holomorphic.joint_local hardy ho cut inter hp hd hq H hH hi
  obtain ⟨j,hj⟩ := Geometry.pigeon _ (Nat.mul_pos hp hq) ha
  have hl : target p q k ≤ a j := (target_le hk).mpr (by simpa [size,hs] using hj)
  have ht := target_pos hp hq hk
  refine ⟨j,(le_trans ?_ (he j (ht.trans_le hl))).trans (by gcongr; exact hM _)⟩
  exact phi_mono (by exact_mod_cast hp) (by exact_mod_cast hd) (by exact_mod_cast hq)
    (by exact_mod_cast ht) (by exact_mod_cast hl)

theorem strong_tail [Nonempty A] (hardy : HardyCoordinates window) (ho : LocalOpen)
    (cut : Hyperplane) (inter : Intersection)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) (hε : 0 ≤ ε)
    (h : Valid (realRules false) D (uniform A) c ε) (ha : Isolated D (threshold (size A) ε)) :
    ∀ᵐ u : XY p d q → ℝ, c-ε ≤ (uniform A).mass
      (event D u (ComplexCost p d q (threshold (size A) ε))) := by
  filter_upwards [ha] with u hu
  apply Law.gap _ _ (h.complete _ (correct_graph u))
  by_contra! he
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq ((Deck.cut hε _).mp he)
  have ha : s ⊆ accept D (graphPoint u) := hs.trans Finset.sdiff_subset
  obtain ⟨i,hi⟩ := (hu s ha hc).price hardy ho cut inter hp hd hq (threshold_pos _ _) hc
  exact (Finset.mem_sdiff.mp (hs i.2)).2 (Finset.mem_filter.mpr ⟨ha i.2,hi⟩)

end Continuation

end Machines

end MatrixComplexity.LimitedRandomness
