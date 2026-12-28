import MatrixComplexityLean.PreprocessedLocalBound
import MatrixComplexityLean.CircuitRationalOutputs

/-! # The dimension of the shifted score space over the rationals -/

noncomputable section

namespace MatrixComplexity.PreprocessedAttention

open Functional Set Filter MatrixProductVerification.ReverseCompiler
  Module CircuitWork MeasureTheory
open scoped Topology

variable {b n d s : ℕ} {U : Set (Query b d)} {x₀ : Query b d}
  {k : Keys n d} {v : Fin (n+1) → ℝ}

def keyDiff (k : Keys n d) (j : Fin n) (a : Fin (d+1)) := k (j.succ,a) - k (0,a)
def keySpan (k : Keys n d) := Submodule.span ℚ (range (keyDiff k))
def keyDimension (k : Keys n d) := finrank ℚ (keySpan k)

instance (k : Keys n d) : Module.Finite ℚ (keySpan k) :=
  Module.Finite.span_of_finite ℚ (Set.finite_range _)

def scoreRow (U : Set (Query b d)) (x₀ : Query b d) (i : Fin b) :
    (Fin (d+1) → ℝ) →ₗ[ℚ] Scalar (QPort b d) where
  toFun w := U.indicator fun x => ∑ a, (x (i,a) - x₀ (i,a)) * w a
  map_add' w z := by
    funext x
    by_cases hx : x ∈ U
    · simp [indicator_of_mem hx,mul_add,Finset.sum_add_distrib]
    · simp [indicator_of_notMem hx]
  map_smul' q w := by
    funext x
    by_cases hx : x ∈ U
    · simp [indicator_of_mem hx, Rat.smul_def,Finset.mul_sum,mul_left_comm]
    · simp [indicator_of_notMem hx]

theorem scoreRow_keyDiff (U : Set (Query b d)) (x₀ : Query b d) (k : Keys n d)
    (i : Fin b) (j : Fin n) :
    scoreRow U x₀ i (keyDiff k j) =
      shift U x₀ (fun x => differences b k x (i,j)) := by
  funext x
  by_cases hx : x ∈ U
  · simp [scoreRow,indicator_of_mem hx,shift,differences,keyMatrix,queries,
      Matrix.mul_apply,referenceKeyDifferences,keyDiff,sub_mul,Finset.sum_sub_distrib]
  · simp [scoreRow,shift,indicator_of_notMem hx]

def scoreFamily (U : Set (Query b d)) (x₀ : Query b d) (k : Keys n d) :
    (Fin b → keySpan k) →ₗ[ℚ] Scalar (QPort b d) where
  toFun w := ∑ i, scoreRow U x₀ i (w i)
  map_add' w z := by simp [Finset.sum_add_distrib]
  map_smul' q w := by simp [Finset.smul_sum]

theorem scoreFamily_injective (hx : U ∈ 𝓝 x₀) (k : Keys n d) :
    Function.Injective (scoreFamily U x₀ k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  funext i
  apply Subtype.ext
  funext a
  let u : Query b d := Pi.single (i,a) 1
  have ht : Tendsto (fun t : ℝ => x₀ + t • u) (𝓝 0) (𝓝 x₀) := by
    simpa using! ((continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun t : ℝ => x₀ + t • u)).continuousAt (x:=0)).tendsto
  have he : (fun t : ℝ => t * (w i).val a) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [ht.eventually hx] with t h
    have hq := congrFun hw (x₀ + t • u)
    simp only [scoreFamily,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,scoreRow,
      indicator_of_mem h,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_cancel_left,
      Pi.zero_apply] at hq
    have eh (j : Fin b) (l : Fin (d+1)) :
        t * u (j,l) * (w j).val l = if i = j then if a = l then t * (w j).val l else 0 else 0 := by
      by_cases h₁ : i = j <;> by_cases h₂ : a = l <;>
        simp [u,h₁,h₂,Ne.symm]
    simp_rw [eh] at hq
    simpa using hq
  have h := he.deriv_eq
  rw [((hasDerivAt_id' (0:ℝ)).mul_const _).deriv,(hasDerivAt_const _ _).deriv,one_mul] at h
  exact h

theorem dimension_le_of_span (hx : U ∈ 𝓝 x₀) {H : Type} [Fintype H]
    (g : H → Scalar (QPort b d))
    (hm : ∀ i j, shift U x₀ (fun x => differences b k x (i,j)) ∈ Submodule.span ℚ (range g)) :
    b*keyDimension k ≤ Fintype.card H := by
  let S := Submodule.span ℚ (range g)
  have h (i : Fin b) : keySpan k ≤ S.comap (scoreRow U x₀ i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change scoreRow U x₀ i (keyDiff k j) ∈ S
    rw [scoreRow_keyDiff]
    exact hm i j
  have ht (w : Fin b → keySpan k) : scoreFamily U x₀ k w ∈ S :=
    by
      change (∑ i, scoreRow U x₀ i (w i).val) ∈ S
      exact S.sum_mem fun i _ => h i (w i).property
  let A := (scoreFamily U x₀ k).codRestrict S ht
  have ha : Function.Injective A := fun _ _ he =>
    scoreFamily_injective hx k (congrArg Subtype.val he)
  letI : Module.Finite ℚ S := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  have hr := LinearMap.finrank_le_finrank_of_injective ha
  rw [Module.finrank_pi_fintype] at hr
  exact (show b*keyDimension k ≤ Module.finrank ℚ S by
    simpa [keyDimension] using hr).trans (finrank_range_le_card g)

theorem transcendental_lower (ho : IsOpen U) (hu : U.Nonempty)
    (hk : GenericPreprocessedKeys k) (hv : ∃ i j, v i ≠ v j) (h : TC U (answer b k v) s) :
    b * keyDimension k ≤ s := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp ho x hx
  let W := Metric.ball x δ
  have hx' : x ∈ W := Metric.mem_ball_self hδ
  apply tc_lower_of_source ⟨_,hx'⟩ _ (h.restrict hsub)
  intro t P out hr he
  have hπ := differences_in_trace Metric.isOpen_ball (convex_ball x δ).isPreconnected
    hx' hk hv P out hr he
  simpa only [Fintype.card_fin] using dimension_le_of_span (k:=k)
    (Metric.isOpen_ball.mem_nhds hx') (fun i => shift W x (sourceTrace P id i))
    (fun i j => hπ (i,j))

/-- Each nonzero rational relation is contained in a proper real
hyperplane already in the first coordinates. -/
theorem generic_keyDimension (n d : ℕ) : ∀ᵐ k : Keys n d, keyDimension k = n := by
  let a (q : Fin n → ℚ) : Keys n d →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ j, (q j:ℝ) * keyDiff x j 0
      map_add' := by
        intro x y
        simp only [keyDiff,Pi.add_apply,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      map_smul' := by
        intro c x
        simp only [keyDiff,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  have hn (q : {q : Fin n → ℚ // q ≠ 0}) :
      volume (LinearMap.ker (a q.val) : Set (Keys n d)) = 0 := by
    apply Measure.addHaar_submodule
    intro he
    apply q.property
    funext j
    let u : Keys n d := fun p => if p.1 = j.succ then 1 else 0
    have hu : u ∈ LinearMap.ker (a q.val) := he.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hu
    simpa [a,keyDiff,u,(Fin.succ_ne_zero j).symm] using hu
  have hh := measure_iUnion_null hn
  filter_upwards [show ∀ᵐ k : Keys n d, k ∉ ⋃ q : {q : Fin n → ℚ // q ≠ 0},
    (LinearMap.ker (a q.val) : Set (Keys n d)) from ae_iff.mpr (measure_mono_null (fun _ h => not_not.mp h) hh)] with k hk
  have hi : LinearIndependent ℚ (keyDiff k) := by
    apply Fintype.linearIndependent_iff.mpr
    intro q hq j
    by_contra hj
    let w : {q : Fin n → ℚ // q ≠ 0} := ⟨q,fun hz => hj (congrFun hz j)⟩
    apply hk
    refine mem_iUnion.mpr ⟨w,?_⟩
    change (∑ i, (q i:ℝ)*keyDiff k i 0) = 0
    simpa [Rat.smul_def] using congrFun hq 0
  simpa [keyDimension,keySpan] using! finrank_span_eq_card hi

end MatrixComplexity.PreprocessedAttention
