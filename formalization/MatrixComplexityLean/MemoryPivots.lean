import MatrixComplexityLean.MemoryJointCharge
import MatrixComplexityLean.WeightedProductRanks

/-! # Degenerating a product projection to distinct coordinate measurements -/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention

open CircuitWork ArithmeticInputCode MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler
open Set

variable {n d q : ℕ}

open DeltaRule Filter Module
open scoped Topology

variable {m k r : ℕ} {I J K F R : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [Fintype R]

/-- The measured outputs consist of linear combinations of product entries. -/
def measured (J : Type) [DecidableEq J] (w : F → I × K → ℝ)
    (x : I × J) (y : J × K) (f : F) : ℝ :=
  if x.2 = y.1 then w f (x.1,y.2) else 0

theorem measured_projection [Fintype I] [Fintype K] (W : Submodule ℝ (I × K → ℝ))
    (x : I × J) (y : J × K) (w : W) :
    projectedCoefficients rectangularCoefficients W x y w =
      measured J (fun u : W => u.val) x y w := by
  have he (o : I × K) : rectangularCoefficients x y o =
      if (x.1,y.2) = o then (if x.2 = y.1 then (1:ℝ) else 0) else 0 := by
    simp only [rectangularCoefficients,Prod.ext_iff]
    split_ifs <;> grind
  simp only [projectedCoefficients,he,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,measured]

/-- The coefficient rows have a coordinate limit. The rank bound is needed
only away from zero and is always a bound on ordinary rank. -/
def Access (J R : Type) [DecidableEq J] [Fintype R] (p : F → I × K) : Prop :=
  ∃ w : ℝ → F → I × K → ℝ,
    (∀ f o, ContinuousAt (fun t => w t f o) 0) ∧
    (∀ f o, w 0 f o = if p f = o then 1 else 0) ∧
    ∀ t, 0 < t → Nonempty (CoefficientDecomposition (measured J (w t)) R)

theorem Access.restrict {p : F → I × K} (h : Access J R p) {E : Type} (e : E → F) :
    Access J R (p ∘ e) := by
  obtain ⟨w,hc,he,hd⟩ := h
  refine ⟨fun t f => w t (e f),fun f => hc (e f),fun f => he (e f),fun t ht => ?_⟩
  obtain ⟨D⟩ := hd t ht
  exact ⟨D.pullback id id e⟩

theorem pivot_set {O : Type} [Fintype O] (μ : O → ℕ)
    (W : Submodule ℝ (O → ℝ)) (hk : k ≤ finrank ℝ W) :
    ∃ E : Finset O, E.card = k ∧ ∀ e ∈ E, ∃ w : W,
      w.val e = 1 ∧ ∀ o, μ o < μ e → w.val o = 0 := by
  classical
  let L (e : O) := ∃ w : W, w.val e = 1 ∧ ∀ o, μ o < μ e → w.val o = 0
  let S := Finset.univ.filter L
  let B : W →ₗ[ℝ] (↥S → ℝ) := LinearMap.pi fun e => (LinearMap.proj e.val).comp W.subtype
  have hi : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro y hy
    change y = 0
    by_contra hn
    have hu : ∃ o, y.val o ≠ 0 := by
      by_contra! hu
      exact hn (Subtype.ext (funext hu))
    let A := Finset.univ.filter fun o => y.val o ≠ 0
    obtain ⟨o,ho,hm⟩ := Finset.exists_min_image A μ
      (show A.Nonempty from ⟨hu.choose,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu.choose_spec⟩⟩)
    have hne := (Finset.mem_filter.mp ho).2
    have ho' : o ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(y.val o)⁻¹ • y,
        inv_mul_cancel₀ hne,fun a ha => ?_⟩
      have hz : y.val a = 0 := by
        by_contra hz
        exact (hm a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)).not_gt ha
      change (y.val o)⁻¹ * y.val a = 0
      rw [hz,mul_zero]
    exact hne (congrFun (LinearMap.mem_ker.mp hy) ⟨o,ho'⟩)
  have hv := hk.trans (LinearMap.finrank_le_finrank_of_injective hi)
  rw [finrank_fintype_fun_eq_card,Fintype.card_coe] at hv
  obtain ⟨E,hE,he⟩ := Finset.exists_subset_card_eq hv
  exact ⟨E,he,fun e h => (Finset.mem_filter.mp (hE h)).2⟩

def orderWeight (o : Fin n × Fin m) := (finProdFinEquiv o).val

theorem access_pivots (W : Submodule ℝ (Fin n × Fin m → ℝ)) (hk : k ≤ finrank ℝ W)
    (D : CoefficientDecomposition (projectedCoefficients
      (rectangularCoefficients (I := Fin n) (J := J) (K := Fin m)) W) R) :
    ∃ E : Finset (Fin n × Fin m), E.card = k ∧ Access J R (fun f : ↥E => f.val) := by
  obtain ⟨E,hE,h⟩ := pivot_set orderWeight W hk
  choose b hb hz using fun e : ↥E => h e.val e.prop
  let w (t : ℝ) (e : ↥E) (o : Fin n × Fin m) :=
    t ^ (orderWeight o - orderWeight e.val) * (b e).val o
  refine ⟨E,hE,w,fun e o => by unfold w; fun_prop,?_,?_⟩
  · intro e o
    by_cases he : e.val = o
    · subst o
      simp [w,hb]
    rw [if_neg he]
    rcases lt_or_ge (orderWeight o) (orderWeight e.val) with hl|hl
    · simp [w,hz e o hl]
    have hlt := hl.lt_of_ne (fun h' => he (finProdFinEquiv.injective (Fin.ext h')))
    simp [w,zero_pow (Nat.sub_pos_of_lt hlt).ne']
  intro t ht
  have hs (e : ↥E) (o : Fin n × Fin m) : w t e o =
      t^(m*o.1.val) * t^o.2.val * (b e).val o / t^(orderWeight e.val) := by
    rw [mul_comm (t^(_*_)),← pow_add]
    change w t e o = t^(orderWeight o) * (b e).val o / _
    rcases le_or_gt (orderWeight e.val) (orderWeight o) with hle|hlt
    · unfold w
      rw [pow_sub₀ _ ht.ne' hle]
      ring
    · simp [w,hz e o hlt]
  refine ⟨{
    left := fun r x => t^(m*x.1.val) * D.left r x
    right := fun r y => t^y.2.val * D.right r y
    output := fun r e => D.output r (b e) / t^(orderWeight e.val)
    computes := ?_ }⟩
  intro x y e
  have he : measured J (w t) x y e = t^(m*x.1.val) * t^y.2.val *
      projectedCoefficients rectangularCoefficients W x y (b e) / t^(orderWeight e.val) := by
    rw [measured_projection]
    simp only [measured]
    split
    · exact hs _ _
    · simp
  rw [he,D.computes,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  ring

end MatrixComplexity.MemoryRecomputationAttention
