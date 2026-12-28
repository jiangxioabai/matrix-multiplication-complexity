import MatrixComplexityLean.SeedFibreTypes

/-! # The real projected price under the slice condition -/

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
open Slice
variable [Fintype A] {R : Rules ℝ} {D : Deck A ℝ p d q} {w : Law A}
  {u : XY p d q → ℝ} {c ε : ℝ} {s : Finset A}

theorem SliceAt.lower (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (hr : R.ops = realOps) (hd : 0 < d) (hn : 0 < n) (h : SliceAt R D u s n) :
    ∃ i : s, phi p d q n ≤ 4*((D i (graphPoint u)).gates:ℝ) := by
  obtain ⟨V,hV,hg⟩ := h
  have hs : Smooth R.ops := hr.symm ▸ real_smooth
  choose N H hH using fun i => (hV i).1.freeze hs
  rw [hr] at hH
  let S : Family s p d q (gates D u s) N := H
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp
    (hg.and (eventually_all.mpr (fun i => (hV i).2.1)))
  obtain ⟨z,hz,w,_,G,instG,instC,⟨b⟩⟩ :=
    hardy (Family.vars S) U (Set.univ : Set (Fin n → ℝ)) ho ⟨u,hx⟩ isOpen_univ univ_nonempty
  obtain ⟨⟨i,B,hB,hb⟩,hv⟩ := hu hz
  have hi : Slice.Isolated B (H i) z := by
    have ht := (matrix B (RingHom.id ℝ)).continuous_of_finiteDimensional.tendsto 0
    rw [map_zero] at ht
    have he := (analytic_shift z).continuousAt.tendsto
    rw [shift_zero] at he
    filter_upwards [hb,ht.eventually (he.eventually ((hH i).localize _ (hv i)))]
      with x hx hy using fun hx' => hx (hy hx')
  have he : (H i).vars ⊆ Family.vars S := fun a ha =>
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩
  have hq := local_price b top hd (by simpa [size] using hn) ((hH i).valid _ (hv i))
    ((hH i).holds _ (hv i)) he hB hi
  exact ⟨i,by simpa [size] using hq⟩

variable [Nonempty A]

theorem Valid.sliced (h : Valid R D (uniform A) c ε) (hp : 0 < p) (hq : 0 < q)
    (hε : 0 ≤ ε) (ha : Affine R D) : Sliced R D (threshold (size A) ε) := by
  filter_upwards [ha] with u hu
  exact fun s hs hc => h.affine_slice hp hq hu hs ((cut hε s).mpr hc.ge) hc (threshold_pos _ _)

def SliceCost (p d q k m : ℕ) := phi p d q (target p q k) ≤ 4*(m:ℝ)

theorem Valid.slice_tail (h : Valid R D (uniform A) c ε)
    (hardy : HardyCoordinates realOps) (top : Link.NoRetraction) (hr : R.ops = realOps)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) (hε : 0 ≤ ε)
    (ha : Sliced R D (threshold (size A) ε)) :
    ∀ᵐ u : XY p d q → ℝ, c-ε ≤ (uniform A).mass
      (event D u (SliceCost p d q (threshold (size A) ε))) := by
  filter_upwards [ha] with u hu
  apply Law.gap _ _ (h.complete _ (correct_graph u))
  by_contra! he
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq ((cut hε _).mp he)
  have ha : s ⊆ accept D (graphPoint u) := hs.trans Finset.sdiff_subset
  obtain ⟨i,hi⟩ := (hu s ha hc).lower hardy top hr hd (target_pos hp hq (threshold_pos _ _))
  exact (Finset.mem_sdiff.mp (hs i.2)).2 (Finset.mem_filter.mpr ⟨ha i.2,hi⟩)

end Deck

end Machines

end MatrixComplexity.LimitedRandomness
