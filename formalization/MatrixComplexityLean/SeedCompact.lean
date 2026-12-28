import MatrixComplexityLean.SeedDisk

/-! # Uniform small parameters and a strict descent step -/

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

theorem uniform {V W : Type} [TopologicalSpace V] {s : Set V} {l : Filter W}
    (hs : IsCompact s) {P : V → W → Prop}
    (h : ∀ x ∈ s, ∀ᶠ z in 𝓝 x ×ˢ l, P z.1 z.2) :
    ∀ᶠ t in l, ∀ x ∈ s, P x t := by
  choose! U hU B hB he using fun x hx => Filter.mem_prod_iff.mp (h x hx)
  obtain ⟨a,ha,hc⟩ := hs.elim_nhds_subcover U hU
  have hh : ∀ᶠ t in l, ∀ i ∈ a, t ∈ B i :=
    (eventually_all_finset a).mpr fun i hi => hB i (ha i hi)
  filter_upwards [hh] with t ht x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hx)
  obtain ⟨e,hu⟩ := mem_iUnion.mp hi
  exact he i (ha i e) (show (x,t) ∈ U i ×ˢ B i from ⟨hu,ht i e⟩)

theorem step_down {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {D : V →L[ℝ] ℝ} {v z : V}
    {W : Type} {l : Filter W} {u a : W → V} {k : W → ℝ}
    (hf : HasStrictFDerivAt f D z) (hu : Tendsto u l (𝓝 z)) (ha : Tendsto a l (𝓝 v))
    (hk : Tendsto k l puncture) (hd : D v < 0) :
    ∀ᶠ w in l, f (u w + k w • a w) < f (u w) := by
  let c := -D v/2
  let M := ‖v‖+1
  have hc : 0 < c := by unfold c; linarith
  have hm : 0 < M := by unfold M; positivity
  have ht : Tendsto k l (𝓝 0) := hk.mono_right nhdsWithin_le_nhds
  have hu' : Tendsto (fun w => u w + k w • a w) l (𝓝 z) := by
    simpa using hu.add (ht.smul ha)
  have he := hf.isLittleO.def (div_pos hc hm)
  have hb : D v < -c := by unfold c; linarith
  filter_upwards [(hu'.prodMk_nhds hu).eventually he,
    hk.eventually self_mem_nhdsWithin,
    ha.norm.eventually (gt_mem_nhds (show ‖v‖ < M by unfold M; linarith)),
    (D.continuous.continuousAt.tendsto.comp ha).eventually (gt_mem_nhds hb)] with w hw hp h1 h2
  have h3 : 0 < k w := hp
  change ‖a w‖ < M at h1
  change D (a w) < -c at h2
  rw [add_sub_cancel_left,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos h3] at hw
  have hl := (le_abs_self _).trans hw
  have hg : c / M * (k w * ‖a w‖) ≤ k w * c := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1.le h3.le)
      (div_pos hc hm).le) ?_
    field_simp <;> exact le_rfl
  linarith [hl.trans hg,mul_lt_mul_of_pos_left h2 h3]

end Link

end MatrixComplexity.LimitedRandomness
