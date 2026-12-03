import MatrixComplexityLean.VerificationSignStabilization
import Mathlib.Tactic.Linarith
import Mathlib.Topology.ContinuousOn

/-!
# The first band of a cylindrical decomposition

On an open base cell, a compatible cylindrical decomposition of a strip
has finitely many sections and bands. Compatibility with the zero section
keeps a band's lower endpoint either at zero everywhere or strictly above it.
The first band then contains a strip of uniform positive height on an open
subcell.
-/

namespace MatrixComplexity.MatrixProductVerification

open Filter Set
open scoped Topology

variable {B D : Type*} [TopologicalSpace B] [Finite D]

/-- Extract the first band from a finite compatible stack over an open base
cell. The shape of the first band follows from the finite interval cover
in the vertical coordinate. -/
theorem exists_open_uniform_firstBand
    {U : Set B} (hU : IsOpen U) (hne : U.Nonempty)
    {τ : ℝ} (hτ : 0 < τ) (cell : D → B → Set ℝ)
    (hcover : ∀ x ∈ U, ∀ t ∈ Ioo 0 τ, ∃ d, t ∈ cell d x)
    (hbands : ∀ d, (∃ f : B → ℝ, ∀ x ∈ U, cell d x = {f x}) ∨
      ∃ lo hi : B → ℝ, ContinuousOn hi U ∧
        ((∀ x ∈ U, lo x = 0) ∨ (∀ x ∈ U, 0 < lo x)) ∧
        (∀ x ∈ U, cell d x = Ioo (lo x) (hi x))) :
    ∃ (d : D) (W : Set B) (δ : ℝ), IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧
      0 < δ ∧ δ ≤ τ ∧ ∀ x ∈ W, Ioo 0 δ ⊆ cell d x := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hint (d : D) : OrdConnected (cell d x₀) := by
    rcases hbands d with ⟨f, hf⟩ | ⟨lo, hi, _, _, hb⟩
    · rw [hf x₀ hx₀]
      infer_instance
    · rw [hb x₀ hx₀]
      infer_instance
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 τ := Ioo_mem_nhdsGT hτ
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ d, t ∈ cell d x₀ :=
    hsmall.mono (hcover x₀ hx₀)
  obtain ⟨d, hd⟩ := exists_eventually_mem_of_ordConnected_cover (fun d => cell d x₀) hint hnear
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hd
  change 0 < b at hb
  change Ioo 0 b ⊆ cell d x₀ at hsub
  rcases hbands d with ⟨f, hf⟩ | ⟨lo, hi, hhi, hfloor, hcell⟩
  · have h₁ := hsub (show b / 2 ∈ Ioo 0 b from ⟨half_pos hb, half_lt_self hb⟩)
    have h₂ := hsub (show b / 4 ∈ Ioo 0 b from
      ⟨div_pos hb (by norm_num), by linarith⟩)
    rw [hf x₀ hx₀, mem_singleton_iff] at h₁ h₂
    exact False.elim (by linarith)
  · have hzero : ∀ x ∈ U, lo x = 0 := by
      rcases hfloor with hzero | hpos
      · exact hzero
      · have ha : 0 < min b (lo x₀) := lt_min hb (hpos x₀ hx₀)
        have ht : min b (lo x₀) / 2 < min b (lo x₀) := half_lt_self ha
        have hmem := hsub (show min b (lo x₀) / 2 ∈ Ioo 0 b from
          ⟨half_pos ha, ht.trans_le (min_le_left _ _)⟩)
        rw [hcell x₀ hx₀] at hmem
        exact False.elim ((not_lt_of_gt (ht.trans_le (min_le_right _ _))) hmem.1)
    have hheight : 0 < hi x₀ := by
      have hmem := hsub (show b / 2 ∈ Ioo 0 b from ⟨half_pos hb, half_lt_self hb⟩)
      rw [hcell x₀ hx₀] at hmem
      exact (half_pos hb).trans hmem.2
    let δ := min τ (hi x₀ / 2)
    let W := U ∩ hi ⁻¹' Ioi δ
    have hδ : 0 < δ := lt_min hτ (half_pos hheight)
    have hδhi : δ < hi x₀ := (min_le_right _ _).trans_lt (half_lt_self hheight)
    have hW : IsOpen W := hhi.isOpen_inter_preimage hU isOpen_Ioi
    refine ⟨d, W, δ, hW, ⟨x₀, hx₀, hδhi⟩, inter_subset_left, hδ, min_le_left _ _, ?_⟩
    intro x hx t ht
    rw [hcell x hx.1, hzero x hx.1]
    exact ⟨ht.1, ht.2.trans hx.2⟩

end MatrixComplexity.MatrixProductVerification
