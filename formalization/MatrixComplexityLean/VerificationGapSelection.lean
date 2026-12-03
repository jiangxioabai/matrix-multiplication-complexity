import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Selecting a uniform signed gap on an open set

If each point eventually keeps one of finitely many signed coefficient gaps
and the gap functions are continuous in the base point, a Baire argument
gives one sign and one threshold that work on a nonempty open set.
-/

namespace MatrixComplexity.MatrixProductVerification

open Set

/-- A countable family of tails that covers the pointwise eventual behavior
suffices. The parameter space can be continuous, as for positive real tilts. -/
theorem exists_open_uniform_signed_gap_on_tails {X I T : Type*}
    [TopologicalSpace X] [BaireSpace X] [Nonempty X] [Finite I]
    (tails : ℕ → Set T) (gap : I → T → X → ℝ) (threshold : ℝ)
    (hcont : ∀ i n, ∀ t ∈ tails n, Continuous (gap i t))
    (hpointwise : ∀ x : X, ∃ (i : I) (n : ℕ), ∀ t ∈ tails n, threshold ≤ gap i t x) :
    ∃ (i : I) (n : ℕ) (U : Set X), IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ U, ∀ t ∈ tails n, threshold ≤ gap i t x := by
  let C (p : I × ℕ) : Set X := ⋂ t : tails p.2, {x | threshold ≤ gap p.1 t x}
  have hC (p : I × ℕ) : IsClosed (C p) :=
    isClosed_iInter fun t => isClosed_le continuous_const (hcont p.1 p.2 t t.property)
  have hmem (p : I × ℕ) (x : X) :
      x ∈ C p ↔ ∀ t ∈ tails p.2, threshold ≤ gap p.1 t x := by
    simp [C]
  have hex : ∃ p, (interior (C p)).Nonempty := by
    by_contra h
    have hd (p : I × ℕ) : Dense (C p)ᶜ :=
      interior_eq_empty_iff_dense_compl.mp
        (not_nonempty_iff_eq_empty.mp (fun hn => h ⟨p, hn⟩))
    obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen (fun p => (hC p).isOpen_compl) hd).nonempty
    obtain ⟨i, n, hn⟩ := hpointwise x
    exact (mem_iInter.mp hx (i, n)) ((hmem (i, n) x).mpr hn)
  obtain ⟨⟨i, n⟩, hU⟩ := hex
  refine ⟨i, n, interior (C (i, n)), isOpen_interior, hU, ?_⟩
  intro x hx
  exact (hmem (i, n) x).mp (interior_subset hx)

/-- The uniform signed gap principle with globally continuous gap functions
in the base point. -/
theorem exists_open_uniform_signed_gap {X I T : Type*}
    [TopologicalSpace X] [BaireSpace X] [Nonempty X] [Finite I]
    (tails : ℕ → Set T) (gap : I → T → X → ℝ) (threshold : ℝ)
    (hcont : ∀ i t, Continuous (gap i t))
    (hpointwise : ∀ x : X, ∃ (i : I) (n : ℕ), ∀ t ∈ tails n, threshold ≤ gap i t x) :
    ∃ (i : I) (n : ℕ) (U : Set X), IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ U, ∀ t ∈ tails n, threshold ≤ gap i t x :=
  exists_open_uniform_signed_gap_on_tails tails gap threshold (fun i _ t _ => hcont i t) hpointwise

end MatrixComplexity.MatrixProductVerification
