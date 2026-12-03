import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Basic.Finite.Sigma
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LeftRightNhds

/-!
# A fixed sign and coefficient near zero

In the border-rank argument, a one-variable set of tilt parameters is tame
when it is a finite union of order-connected sets. For fixed input and tilt
direction, a finite cover by such sets eventually has an individual member
containing all sufficiently small positive parameters.
-/

namespace MatrixComplexity.MatrixProductVerification

open Filter Set
open scoped Topology

private theorem eventually_mem_of_frequently_mem_ordConnected {S : Set ℝ}
    (hS : OrdConnected S) (hfreq : ∃ᶠ t in 𝓝[>] (0 : ℝ), t ∈ S) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ S := by
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨b, hbS, hb⟩ := (hfreq.and_eventually hpos).exists
  apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
  refine ⟨b, hb, fun a ha => ?_⟩
  obtain ⟨c, hcS, hc⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT ha.1)).exists
  exact hS.out hcS hbS ⟨hc.2.le, ha.2.le⟩

/-- In a finite eventual cover by intervals and points, one member contains
a right neighborhood of zero. The pieces may overlap. -/
theorem exists_eventually_mem_of_ordConnected_cover {D : Type*} [Finite D]
    (pieces : D → Set ℝ) (hinterval : ∀ d, OrdConnected (pieces d))
    (hcover : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ d, t ∈ pieces d) :
    ∃ d, ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ pieces d := by
  by_contra hnone
  have hmiss (d : D) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∉ pieces d := by
    by_contra hfreq
    exact hnone ⟨d, eventually_mem_of_frequently_mem_ordConnected (hinterval d) hfreq⟩
  obtain ⟨t, ht, hall⟩ := (hcover.and (eventually_all.mpr hmiss)).exists
  obtain ⟨d, hd⟩ := ht
  exact hall d hd

/-- Finite interval decompositions of each coefficient-gap set suffice to
stabilize one gap. In an o-minimal structure this premise comes from the
one-variable definable sets, with the input and tilt direction as parameters. -/
theorem exists_eventually_mem_of_finite_interval_cover {D : Type*} [Finite D]
    (S : D → Set ℝ) (pieces : D → Finset (Set ℝ))
    (hinterval : ∀ d P, P ∈ pieces d → OrdConnected P)
    (hunion : ∀ d t, t ∈ S d ↔ ∃ P ∈ pieces d, t ∈ P)
    (hcover : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ d, t ∈ S d) :
    ∃ d, ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ S d := by
  let E := Σ d : D, {P : Set ℝ // P ∈ pieces d}
  let piece (e : E) : Set ℝ := e.2.val
  have hcover' : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ e : E, t ∈ piece e := by
    filter_upwards [hcover] with t ht
    obtain ⟨d, hd⟩ := ht
    obtain ⟨P, hP, htP⟩ := (hunion d t).mp hd
    exact ⟨⟨d, ⟨P, hP⟩⟩, htP⟩
  obtain ⟨e, he⟩ := exists_eventually_mem_of_ordConnected_cover piece
    (fun e => hinterval e.1 e.2.val e.2.property) hcover'
  exact ⟨e.1, he.mono (fun t ht => (hunion e.1 t).mpr ⟨e.2.val, e.2.property, ht⟩)⟩

/-- A countable neighborhood basis for the positive-side tilt limit. -/
noncomputable def positiveTiltTails (n : ℕ) : Set ℝ :=
  Ioo 0 (1 / ((n : ℝ) + 1))

theorem positiveTiltTails_mem (n : ℕ) : positiveTiltTails n ∈ 𝓝[>] (0 : ℝ) := by
  unfold positiveTiltTails
  apply Ioo_mem_nhdsGT
  exact one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)

theorem exists_positiveTiltTails_subset {S : Set ℝ} (hS : S ∈ 𝓝[>] (0 : ℝ)) :
    ∃ n, positiveTiltTails n ⊆ S := by
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hS
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < b from hb)
  exact ⟨n, fun _ ht => hsub ⟨ht.1, ht.2.trans hn⟩⟩

end MatrixComplexity.MatrixProductVerification
