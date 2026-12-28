import MatrixComplexityLean.SeedForms

/-! # Leading coordinates and normalized one-parameter limits -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

variable [RCLike F] [Fintype I] {U : Submodule F (I → F)} {μ : I → ℤ}

def pivots (U : Submodule F (I → F)) (μ : I → ℤ) :=
  Finset.univ.filter fun i => ∃ f ∈ U, f i ≠ 0 ∧ ∀ j, μ j < μ i → f j = 0

theorem pivots_size (U : Submodule F (I → F)) (μ : I → ℤ) :
    Module.finrank F U ≤ (pivots U μ).card := by
  let R : U →ₗ[F] (pivots U μ → F) :=
    ⟨⟨fun f i => f.val i.val,by intros; rfl⟩,by intros; rfl⟩
  have h : Function.Injective R := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra he
    let S := Finset.univ.filter fun i => f.val i ≠ 0
    have hs : S.Nonempty := by
      by_contra! hn
      apply he
      ext i
      simpa [S] using (show i ∉ S by simp [hn])
    obtain ⟨i,hi,hm⟩ := Finset.exists_min_image S μ hs
    have hn := (Finset.mem_filter.mp hi).2
    have hp : i ∈ pivots U μ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.val,f.property,hn,fun j hj => ?_⟩
      by_contra h0
      exact hj.not_ge (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩))
    exact hn (congrFun hf ⟨i,hp⟩)
  simpa only [Module.finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective h

theorem all_pivots (μ : I → ℤ) :
    pivots (⊤ : Submodule F (I → F)) μ = Finset.univ := by
  ext i
  refine iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _,unitV F i,by simp,by simp,?_⟩)
    (Finset.mem_univ _)
  exact fun j h => if_neg (by intro he; subst i; exact lt_irrefl _ h)

def tilt (μ : I → ℤ) (t : ℝ) (f : I → F) (i : I) := (t:F) ^ μ i * f i

theorem converging (hm : Function.Injective μ) (i : pivots U μ) :
    ∃ f : ℝ → U, Tendsto (fun t => tilt μ t (f t).val) (𝓝[>] 0) (𝓝 (unitV F i.val)) := by
  obtain ⟨g,hg,hi,he⟩ := (Finset.mem_filter.mp i.property).2
  let f (t : ℝ) : U := ⟨((t:F) ^ (-μ i.val) * (g i.val)⁻¹) • g, U.smul_mem _ hg⟩
  refine ⟨f,tendsto_pi_nhds.mpr fun j => ?_⟩
  by_cases hj : i.val = j
  · subst j
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (t:F) ≠ 0 := RCLike.ofReal_ne_zero.mpr (ne_of_gt ht)
    simp only [tilt,f,Pi.smul_apply,smul_eq_mul,zpow_neg,unitV_at,if_true]
    field_simp
  rw [unitV_at,if_neg hj]
  rcases lt_or_gt_of_ne (hm.ne hj) with h|h
  · let k := (μ j - μ i.val).toNat
    have hk : (k:ℤ) = μ j - μ i.val := Int.toNat_of_nonneg (by omega)
    have hp : 0 < k := by omega
    have hs : Tendsto (fun t : ℝ => (t:F)^k * ((g i.val)⁻¹*g j)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => (t:F)^k * ((g i.val)⁻¹*g j)) := by fun_prop
      simpa [zero_pow hp.ne'] using hc.continuousWithinAt (s:=Ioi 0) (x:=0) |>.tendsto
    apply hs.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (t:F) ≠ 0 := RCLike.ofReal_ne_zero.mpr (ne_of_gt ht)
    simp only [tilt,f,Pi.smul_apply,smul_eq_mul,← zpow_natCast,hk,sub_eq_add_neg,zpow_add₀ ht',
      mul_assoc]
  · simpa [tilt,f,he j h] using (tendsto_const_nhds (x:=(0:F)) (f:=𝓝[>] (0:ℝ)))

end MatrixComplexity.LimitedRandomness
