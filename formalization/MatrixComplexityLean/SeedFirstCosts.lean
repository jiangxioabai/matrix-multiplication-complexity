import MatrixComplexityLean.SeedTailBound
import MatrixComplexityLean.SeedFirstInterval

/-! # Counting independent observations in the first two cost intervals -/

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

open Singular Geometry
variable {M N : A → ℕ} {H : Family A p d q M N}
def rateAt (d m : ℕ) := if m = 2*d then 2 else 1

theorem simultaneous_room (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q)
    (hm : ∀ i, M i ≤ 2*d) {U : Set (XY p d q → ℝ)}
    (ho : IsOpen U) (hn : U.Nonempty) (ha : ∀ x ∈ U, ∀ i, holds (H i) x) (s : Finset A) :
    ∃ V, Inside U V ∧ ∀ x ∈ V, ∀ i ∈ s, room (H i) x (rateAt d (M i)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨U,⟨Subset.rfl,ho,hn⟩,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨V,hv,h⟩ := ih
    obtain ⟨D,hd,hg⟩ := budget_room hardy top hp hd hq (hm i) hv.2.1 hv.2.2
      (fun x hx => ha x (hv.1 hx) i)
    refine ⟨D,⟨hd.1.trans hv.1,hd.2⟩,?_⟩
    intro x hx j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hg x hx
    exact h x (hd.1 hx) _ hj

theorem small_count (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) (hm : ∀ i, M i ≤ 2*d)
    {x : XY p d q → ℝ} (h : Isolates realOps H x) :
    p*q ≤ ∑ i, rateAt d (M i) := by
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp h
  obtain ⟨V,hv,he⟩ := simultaneous_room (H:=H) hardy top hp hd hq hm ho ⟨x,hx⟩
    (fun _ h => (hu h).1) Finset.univ
  obtain ⟨u,hv'⟩ := hv.2.2
  have hh := hu (hv.1 hv')
  have ht : Family.Patch H u := by
    refine ⟨fun i => (hh.1 i).1,?_,hh.2⟩
    filter_upwards [ho.mem_nhds (hv.1 hv')] with z hz i using ((hu hz).1 i).2
  choose W hw hi using fun i => he _ hv' i (Finset.mem_univ _)
  exact (size_hidden _ H ht W hi).trans (Finset.sum_le_sum fun i _ => hw i)

theorem small_bound (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) (hm : m ≤ 2*d)
    (hb : ∀ i, M i ≤ m)
    {x : XY p d q → ℝ} (h : Isolates realOps H x) :
    target p q (rateAt d m) ≤ size A := by
  have hi : 0 < rateAt d m := by unfold rateAt; split <;> omega
  rw [target_le hi,mul_comm (rateAt d m)]
  have hl (i) : rateAt d (M i) ≤ rateAt d m := by
    have ht := hb i
    unfold rateAt
    split <;> split <;> omega
  exact (small_count hardy top hp hd hq (fun i => (hb i).trans hm) h).trans
    ((Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hl i)).trans_eq (by simp [size]))

end Deck

end Machines

end MatrixComplexity.LimitedRandomness
