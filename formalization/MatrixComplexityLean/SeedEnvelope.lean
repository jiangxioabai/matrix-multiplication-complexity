import MatrixComplexityLean.SeedValley

/-! # Bounding the selected critical level between zero and a sublinear loss -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

namespace Link

variable {R b c t : ℝ} {x y z g : I → ℝ}

variable (V : Valley I J R) (w : I → ℝ)

theorem floor_bound {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in puncture, ∀ x ∈ disk I R, -(t*ε) ≤ energy V w t (hori J x) := by
  suffices hh : ∀ᶠ t in puncture, ∀ x ∈ disk I R, x ∈ disk I R →
      t * (dp w x-ε) ≤ V.cost (hori J x) by
    filter_upwards [hh] with t ht x hx
    have eh := ht x hx hx
    have hl : tilt w (hori J x) = dp w x := by
      change dp w x + halfSquare (0:J → ℝ) = _
      simp [halfSquare]
    rw [energy,hl]; linarith
  apply uniform (compact I R)
  intro x hx
  let l := 𝓝 x ×ˢ puncture
  have hv : Tendsto Prod.fst l (𝓝 x) := tendsto_fst
  have ht : Tendsto Prod.snd l puncture := tendsto_snd
  have ha : Continuous (fun y => dp w y) := by unfold dp; fun_prop
  have hd := ((ha.tendsto _).comp hv).sub_const ε
  by_cases h : x = 0
  · have hh : dp w x-ε < 0 := by rw [h,dp_nil]; linarith
    filter_upwards [hd.eventually (gt_mem_nhds hh),ht.eventually self_mem_nhdsWithin]
      with z hz ht' hm
    exact (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht') (le_of_lt hz)).trans (V.minimum _ hm)
  have hs : 0 < V.cost (hori J x) :=
    lt_of_le_of_ne (V.minimum x hx) fun e => h (V.unique x hx e.symm)
  have hu : hori J x ∈ disk (I⊕J) R := by
    change dp (hori J x) (hori J x) ≤ R
    rw [hori_sq]
    exact hx
  have hc : Continuous (hori J : (I → ℝ) → _) := by
    apply continuous_pi
    rintro (i|j)
    · exact continuous_apply i
    · exact continuous_const
  have hy := (V.analytic _ hu).continuousAt.tendsto.comp ((hc.tendsto _).comp hv)
  have ha' := (ht.mono_right nhdsWithin_le_nhds).mul hd
  have hm := (hy.sub ha').eventually (lt_mem_nhds
    (show 0 < V.cost (hori J x) - 0*(dp w x-ε) by simpa using hs))
  exact hm.mono fun _ h' _ => (sub_pos.mp h').le

theorem vert_level (t : ℝ) {y : J → ℝ} (hy : y ∈ disk J R) :
    energy V w t (vert I y) = -(t * (dp y y / 2)) := by
  rw [energy,V.flat _ hy]
  change 0 - t*(dp w 0 + dp y y / 2) = _
  rw [dp_nil,zero_add,zero_sub]

def candidate (z : Sample ℝ (I⊕J)) :=
  z.2 ∈ disk (I⊕J) R ∧ energy V w z.1 z.2 ≤ 0 ∧ crit R z.2 (residual V w z.1 z.2)

theorem envelope (top : NoRetraction) (hR : 0 < R) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in puncture, ∃ z, candidate V w (t,z) ∧ -(t*ε) ≤ energy V w t z := by
  let δ := min ε (R/4)
  have hd : 0 < δ := lt_min he (by positivity)
  have h1 : δ < R/2 := (min_le_right _ _).trans_lt (by linarith)
  filter_upwards [floor_bound V w hd,self_mem_nhdsWithin] with t ht h
  have hp : 0 < t := h
  have hv (y) (hy : y ∈ disk J R) : energy V w t (vert I y) ≤ 0 := by
    rw [vert_level _ _ _ hy]
    exact neg_nonpos.mpr (mul_nonneg hp.le (div_nonneg (pos _) (by norm_num)))
  have hr (y) (hy : y ∈ rim J R) : energy V w t (vert I y) = -(t * (R / 2)) := by
    change dp y y = R at hy
    rw [vert_level V w t hy.le,hy]
  obtain ⟨z,hz,hlo,hhi,hc⟩ := linking top hR (fun _ => energy_analytic V w t) ht hv hr
    (neg_lt_neg (mul_lt_mul_of_pos_left h1 hp))
  rw [energy_grad V w t hz] at hc
  exact ⟨z,⟨hz,hhi,hc⟩,(neg_le_neg (mul_le_mul_of_nonneg_left (min_le_left _ _) hp.le)).trans hlo⟩

end Link

end MatrixComplexity.LimitedRandomness
