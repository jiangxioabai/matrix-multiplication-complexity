import MatrixComplexityLean.SeedPivot

/-! # Residue spaces preserve dimension -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Lens

variable {K : Type} [RCLike F] [Field K] {L : Lens F K}
variable {x y : K} {a b : F}

variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C]

theorem normalized (L : Lens F K) {U : Submodule K (I → K)}
    (hp : 0 < Module.finrank K U) :
    ∃ (w : I → K) (v : I → F) (i : I), w ∈ U ∧ w i = 1 ∧ ∀ j, L.Near (w j) (v j) := by
  obtain ⟨f,hf⟩ := (Module.finrank_pos_iff_exists_ne_zero.mp hp)
  have he : ∃ i ∈ Finset.univ, f.val i ≠ 0 := by
    by_contra! h
    exact hf (Subtype.ext (funext fun i => h i (Finset.mem_univ _)))
  obtain ⟨i,_,hn,h⟩ := L.maximum f.val Finset.univ he
  choose v hv using fun j => h j (Finset.mem_univ _)
  refine ⟨(f.val i)⁻¹ • f.val,v,i,U.smul_mem _ f.property,inv_mul_cancel₀ hn,?_⟩
  intro j
  simpa only [Pi.smul_apply,smul_eq_mul,div_eq_inv_mul] using hv j

theorem shadow_rank (L : Lens F K) (U : Submodule K (I → K)) :
    Module.finrank F (L.shadow U) = Module.finrank K U := by
  by_cases h : Module.finrank K U = 0
  · have hu : U = ⊥ := Submodule.finrank_eq_zero.mp h
    have hv : L.shadow U = ⊥ := by
      rw [hu]
      apply bot_unique
      rintro x ⟨y,hy,he⟩
      rw [Submodule.mem_bot] at hy
      subst y
      rw [Submodule.mem_bot]
      exact (funext fun i => (he i).unique L.small_zero)
    rw [hv,h,finrank_bot]
  obtain ⟨w,v,i,hw,hi,hn⟩ := L.normalized (Nat.pos_of_ne_zero h)
  have hv : v ∈ L.shadow U := ⟨w,hw,hn⟩
  have hi' : v i = 1 := (hn i).unique (hi.symm ▸ L.near_one)
  have lt : Module.finrank K (cutAt U i) < Module.finrank K U := by
    rw [← cutAt_rank hw hi]
    omega
  rw [← cutAt_rank hv hi',← cutAt_rank hw hi,← shadow_cut hw hi hn,
    shadow_rank L (cutAt U i)]
termination_by Module.finrank K U
decreasing_by assumption

omit [Fintype A] [Fintype B] [Fintype C] in
theorem push_border {T : Tri K A B C} {R : Tri F A B C} (h : Terms T r)
    (hR : ∀ i j k, L.Near (T i j k) (R i j k)) : BR R r := by
  obtain ⟨u,v,w,hw⟩ := h
  let S (t : ℝ) (i : A) (j : B) (k : C) := L.read t (T i j k)
  have he (i : A) (j : B) (k : C) : ∀ᶠ t in 𝓝[>] (0:ℝ), S t i j k =
      ∑ a, L.read t (u a i) * L.read t (v a j) * L.read t (w a k) := by
    have h0 (a : Fin r) : ∀ᶠ t in 𝓝[>] (0:ℝ),
        L.read t (u a i * v a j * w a k) = L.read t (u a i) * L.read t (v a j) * L.read t (w a k) := by
      filter_upwards [L.mul (u a i * v a j) (w a k),L.mul (u a i) (v a j)] with t ha hb
      rw [ha,hb]
    filter_upwards [L.sum Finset.univ (fun a => u a i * v a j * w a k),
      eventually_all.mpr h0] with t hu hv
    unfold S
    rw [hw,hu]
    exact Finset.sum_congr rfl fun a _ => hv a
  refine BR.stable (U:=fun t i j k =>
    ∑ a, L.read t (u a i) * L.read t (v a j) * L.read t (w a k)) (l:=𝓝[>] (0:ℝ)) ?_
    (fun i j k => (Tendsto.congr' (he i j k) (hR i j k)))
  exact Eventually.of_forall fun t => Terms.close ⟨fun a i => L.read t (u a i),
    fun a j => L.read t (v a j),fun a k => L.read t (w a k),fun _ _ _ => rfl⟩

end Lens

end MatrixComplexity.LimitedRandomness
