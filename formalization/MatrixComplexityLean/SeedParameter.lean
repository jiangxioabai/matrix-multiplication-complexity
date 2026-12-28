import MatrixComplexityLean.SeedSlopes

/-! # Differentiating in the positive parameter and the generic coordinates -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

theorem secant_points {f g : ℝ → ℝ}
    (hf : Vanishes f) (hd : ∀ᶠ t in puncture, HasDerivAt f (g t) t) :
    ∃ u, Tendsto u puncture puncture ∧ ∀ᶠ t in puncture, g (u t) = f t / t := by
  obtain ⟨a,ha,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hd
  have hr (t) (ht : t ∈ Ioo (0:ℝ) a) : ∃ v ∈ Ioo (0:ℝ) t, g v = f t / t := by
    have hu : HasDerivAt f (g t) t := he ht
    obtain ⟨v,hv,hm⟩ := exists_ratio_hasDerivAt_eq_ratio_slope' f g ht.1 id 1
      (fun x hx => he ⟨hx.1,hx.2.trans ht.2⟩) (fun x _ => hasDerivAt_id x)
      hf (tendsto_id.mono_left nhdsWithin_le_nhds)
      (hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_id.mono_left nhdsWithin_le_nhds)
    refine ⟨v,hv,(eq_div_iff ht.1.ne').mpr ?_⟩
    simpa [mul_comm] using hm
  choose! u hu₀ hu₁ using hr
  have hu : ∀ᶠ t in puncture, u t ∈ Ioo (0:ℝ) t ∧ g (u t) = f t / t :=
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT ha)).mono fun t ht => ⟨hu₀ t ht,hu₁ t ht⟩
  refine ⟨u,tendsto_nhdsWithin_iff.mpr ⟨?_,hu.mono fun _ e => e.1.1⟩,hu.mono fun _ e => e.2⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_id.mono_left nhdsWithin_le_nhds) (hu.mono fun _ e => e.1.1.le)
    (hu.mono fun _ e => e.1.2.le)

theorem Lens.subsequence [RCLike F] {L : Lens F K} {x : K} {u : ℝ → ℝ}
    (hu : Tendsto u puncture puncture)
    (hx : Tendsto (fun t => L.read (u t) x) puncture (𝓝 0)) : L.Small x := by
  rcases L.limit x with ⟨a,ha⟩|hi
  · rwa [tendsto_nhds_unique (ha.comp hu) hx] at ha
  by_cases h0 : x=0
  · exact h0 ▸ L.small_zero
  have hm := hx.mul (hi.comp hu)
  have he : ∀ᶠ t in puncture, L.read (u t) x * (L.read (u t) x⁻¹) = 1 := by
    filter_upwards [hu.eventually (L.mul x x⁻¹),hu.eventually (L.const 1)] with t ht ht'
    rw [← ht,mul_inv_cancel₀ h0,← map_one L.lift]
    exact ht'
  have heq : (0:F) * 0 = 1 :=
    tendsto_nhds_unique (hm.congr' he) tendsto_const_nhds
  simp at heq

theorem Lens.parameter {L : Lens ℝ K} {δ : Motion K} {τ x : K}
    (ht : ∀ᶠ t in puncture, L.read t τ = t)
    (hd : ∀ y : K, ∀ᶠ t in puncture, HasDerivAt (fun r => L.read r y) (L.read t (δ y)) t)
    (hx : L.Small (x/τ)) : L.Small (δ x) := by
  have hτ : L.Small τ := (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
    (ht.mono fun _ e => e.symm)
  have hτ' : τ ≠ 0 := by
    intro he
    obtain ⟨t,h,h0,h1⟩ := (ht.and (L.zero.and self_mem_nhdsWithin)).exists
    rw [he,h0] at h
    exact (show 0<t from h1).ne h
  obtain ⟨u,hu,he⟩ := secant_points
    (show L.Small x by simpa [div_mul_cancel₀ _ hτ'] using hx.mul hτ) (hd x)
  apply Lens.subsequence hu
  refine (show Tendsto _ _ _ from hx).congr' ?_
  filter_upwards [ht,he,L.mul x τ⁻¹,L.inv τ] with t h h' hm hi
  simp only [h',div_eq_mul_inv,hm,hi,h]

end MatrixComplexity.LimitedRandomness
