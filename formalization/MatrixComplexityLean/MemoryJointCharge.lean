import MatrixComplexityLean.MemoryRecomputationProjection

/-! # Counting the directions that can be recovered from stored values

The joint space records a score variation and a slot perturbation with
the same trace. Its two coordinate kernels impose a single storage charge.
The calculation works with an arbitrary (possibly infinite dimensional)
space of tests, using only finite dimensional images.
-/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention
open BilinearAlgorithms Module LinearMap DeltaRule

variable {V A B : Type} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]

theorem factor_of_zero (f : V →ₗ[ℝ] A) (g : V →ₗ[ℝ] B)
    (h : ∀ v, f v = 0 → g v = 0) :
    ∃ r : A →ₗ[ℝ] B, ∀ v, r (f v) = g v := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨r,hr⟩ := (g.comp s).exists_extend
  refine ⟨r,fun v => ?_⟩
  have e : r (f v) = g (s (f.rangeRestrict v)) := DFunLike.congr_fun hr (f.rangeRestrict v)
  rw [e,← sub_eq_zero,← map_sub]
  apply h
  rw [map_sub,sub_eq_zero]
  exact congrArg Subtype.val (DFunLike.congr_fun hs (f.rangeRestrict v))

variable {O H Z I J R : Type} [Fintype O] [Fintype H] [Fintype Z] [Fintype R]

def joint (p : V →ₗ[ℝ] (O → ℝ)) (h : V →ₗ[ℝ] (H → ℝ))
    (g : (Z → ℝ) →ₗ[ℝ] (H → ℝ)) : Submodule ℝ ((O → ℝ) × (Z → ℝ)) where
  carrier := {u | ∃ t, p t = u.1 ∧ h t = g u.2}
  zero_mem' := ⟨0,map_zero p,by simp⟩
  add_mem' := by
    rintro a b ⟨t,hp,hh⟩ ⟨v,vp,vh⟩
    exact ⟨t+v,by simp [hp,vp],by simp [hh,vh]⟩
  smul_mem' := by
    rintro c a ⟨t,hp,hh⟩
    exact ⟨c • t,by simp [hp],by simp [hh]⟩

def scorePairing (w : O → ℝ) : (O → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, w i * x i
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum,mul_left_comm]

theorem annihilate_scores (S : Submodule ℝ (O → ℝ)) :
    ∃ W : Submodule ℝ (O → ℝ), Fintype.card O ≤ finrank ℝ S + finrank ℝ W ∧
      ∀ (w : W) (x : O → ℝ), x ∈ S → scorePairing w x = 0 := by
  let n := finrank ℝ S
  let b := Module.finBasis ℝ S
  let f : (O → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i => scorePairing (b i)
  refine ⟨ker f,?_,?_⟩
  · have hr := f.finrank_range_add_finrank_ker
    have he := (range f).finrank_le
    rw [finrank_fintype_fun_eq_card] at hr
    rw [finrank_fin_fun] at he
    exact hr.symm.le.trans (Nat.add_le_add_right he _)
  · intro w x hx
    let a := (scorePairing (w : O → ℝ)).comp S.subtype
    have hz : a = 0 := by
      apply b.ext
      intro i
      have h : scorePairing (O := O) (b i).val w.val = 0 := congrFun (LinearMap.mem_ker.mp w.prop) i
      change (∑ j, w.val j * (b i).val j) = 0
      change (∑ j, (b i).val j * w.val j) = 0 at h
      simpa only [mul_comm] using h
    exact DFunLike.congr_fun hz ⟨x,hx⟩

/-- The dimension paid by the trace-free directions is recovered from
slot perturbations in the other kernel. The same linear map also gives
a separate bound in terms of the number of slots the gates read. -/
theorem joint_charge (p : V →ₗ[ℝ] (O → ℝ)) (h : V →ₗ[ℝ] (H → ℝ))
    (g : (Z → ℝ) →ₗ[ℝ] (H → ℝ)) (L : (Z → ℝ) →ₗ[ℝ] (O → ℝ))
    (hp : Function.Surjective p)
    (hl : ∀ t, h t = 0 → ∃ z, L z = p t ∧ ∃ t', p t' = 0 ∧ h t' = g z) :
    Fintype.card O ≤ Fintype.card H + Fintype.card Z ∧
    Fintype.card O ≤ Fintype.card H + finrank ℝ (range L) ∧
    ∃ S : Submodule ℝ (O → ℝ), finrank ℝ S ≤ Fintype.card Z ∧
      ∀ t z, h t = g z → p t ∈ S := by
  let Q := joint p h g
  let a := (LinearMap.fst ℝ (O → ℝ) (Z → ℝ)).comp Q.subtype
  let b := (LinearMap.snd ℝ (O → ℝ) (Z → ℝ)).comp Q.subtype
  let c := a.comp (ker b).subtype
  let d := L.comp (b.comp (ker a).subtype)
  have ci : Function.Injective c := by
    intro x y hxy
    exact Subtype.ext (Subtype.ext (Prod.ext hxy
      ((mem_ker.mp x.prop).trans (mem_ker.mp y.prop).symm)))
  have cd : range c ≤ range d := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨t,ht,hh⟩ := x.val.prop
    have hb : x.val.val.2 = 0 := mem_ker.mp x.prop
    rw [hb,map_zero] at hh
    obtain ⟨z,hz,t',ht',hh'⟩ := hl t hh
    exact ⟨⟨⟨(0,z),t',ht',hh'⟩,mem_ker.mpr rfl⟩,hz.trans ht⟩
  have kb : finrank ℝ (ker b) ≤ finrank ℝ (ker a) := by
    rw [← LinearMap.finrank_range_of_inj ci]
    exact (Submodule.finrank_mono cd).trans d.finrank_range_le
  have hd := b.finrank_range_add_finrank_ker
  have hd' := a.finrank_range_add_finrank_ker
  have hb := (range b).finrank_le
  rw [finrank_fintype_fun_eq_card] at hb
  have ha : finrank ℝ (range a) ≤ Fintype.card Z := by omega
  have ht : ∀ t z, h t = g z → p t ∈ range a :=
    fun t z he => ⟨⟨(p t,z),t,rfl,he⟩,rfl⟩
  have bound (S : Submodule ℝ (O → ℝ)) (hs : ∀ t, h t = 0 → p t ∈ S) :
      Fintype.card O ≤ Fintype.card H + finrank ℝ S := by
    obtain ⟨r,hr⟩ := factor_of_zero h (S.mkQ.comp p) (fun t ht =>
      (Submodule.Quotient.mk_eq_zero S).mpr (hs t ht))
    have sr : Function.Surjective r := by
      intro y
      obtain ⟨x,rfl⟩ := S.mkQ_surjective y
      obtain ⟨t,rfl⟩ := hp x
      exact ⟨h t,hr t⟩
    have hu := LinearMap.finrank_le_finrank_of_surjective sr
    have hv := S.finrank_quotient_add_finrank
    rw [finrank_fintype_fun_eq_card] at hu hv
    omega
  refine ⟨(bound (range a) fun t e => ht t 0 (e.trans (map_zero g).symm)).trans
    (Nat.add_le_add_left ha _),bound (range L) ?_,range a,ha,ht⟩
  intro t e
  obtain ⟨z,hz,_⟩ := hl t e
  exact ⟨z,hz⟩

def linear_readout {O' : Type} {T : I → J → H → ℝ} (D : CoefficientDecomposition T R)
    (B : (H → ℝ) →ₗ[ℝ] (O' → ℝ)) :
    CoefficientDecomposition (fun i j => B (T i j)) R where
  left := D.left
  right := D.right
  output r := B (D.output r)
  computes i j o := by
    have he : T i j = ∑ r, (D.left r i * D.right r j) • D.output r := by
      ext k
      simp [Finset.sum_apply,D.computes]
    rw [he,map_sum]
    simp [Finset.sum_apply]

theorem joint_projection (p : V →ₗ[ℝ] (O → ℝ)) (h : V →ₗ[ℝ] (H → ℝ))
    (g : (Z → ℝ) →ₗ[ℝ] (H → ℝ)) (L : (Z → ℝ) →ₗ[ℝ] (O → ℝ))
    (hp : Function.Surjective p)
    (hl : ∀ t, h t = 0 → ∃ z, L z = p t ∧ ∃ t', p t' = 0 ∧ h t' = g z)
    (T : I → J → O → ℝ) {U : I → J → H → ℝ}
    (D : CoefficientDecomposition U R)
    (mixed : ∀ i j, ∃ t z, p t = T i j ∧ h t = U i j + g z) :
    Fintype.card O ≤ Fintype.card H + Fintype.card Z ∧
    Fintype.card O ≤ Fintype.card H + finrank ℝ (range L) ∧
    ∃ W : Submodule ℝ (O → ℝ), Fintype.card O - Fintype.card Z ≤ finrank ℝ W ∧
      Nonempty (CoefficientDecomposition (projectedCoefficients T W) R) := by
  obtain ⟨tc,sz,S,hS,hs⟩ := joint_charge p h g L hp hl
  obtain ⟨W,hw,hW⟩ := annihilate_scores S
  let f := h.comp (LinearMap.fst ℝ V (Z → ℝ)) - g.comp (LinearMap.snd ℝ V (Z → ℝ))
  let k : (O → ℝ) →ₗ[ℝ] (W → ℝ) := LinearMap.pi fun w => scorePairing (O := O) w.val
  obtain ⟨B,hB⟩ := factor_of_zero f (k.comp (p.comp (LinearMap.fst ℝ V (Z → ℝ)))) (by
    rintro ⟨t,z⟩ he
    funext w
    exact hW w _ (hs t z (sub_eq_zero.mp he)))
  refine ⟨tc,sz,W,by omega,?_⟩
  have he : projectedCoefficients T W = (fun i j => B (U i j)) := by
    funext i j
    obtain ⟨t,z,ht,hz⟩ := mixed i j
    have heq : f (t,z) = U i j := by
      change h t - g z = _
      rw [hz,add_sub_cancel_right]
    rw [← heq,hB]
    change projectedCoefficients T W i j = k (p t)
    rw [ht]
    rfl
  rw [he]
  exact ⟨linear_readout D B⟩

end MatrixComplexity.MemoryRecomputationAttention
