import MatrixComplexityLean.AxGateDerivatives

/-! # Extending partially defined differential observations to rational functionals

Both an evaluation of an algebraic variation and a mixed derivative along a
slice respect every rational relation modulo constants. No regularity is
required of functions outside the domain of the observation.
-/

noncomputable section
namespace MatrixComplexity.Functional
open Set Filter MatrixProductVerification.AnalyticRank
open scoped Topology

variable {X : Type}

abbrev Observer (X : Type) := Scalar X →ₗ[ℚ] ℝ
abbrev center (f : Scalar X) := shift univ 0 f

theorem observation_extension (R : Scalar X → ℝ → Prop)
    (hc : ∀ c, R (fun _ => c) 0)
    (hadd : ∀ f g a b, R f a → R g b → R (f+g) (a+b))
    (hscale : ∀ (q : ℚ) f a, R f a → R (q • f) (q • a))
    (unique : ∀ f a b, R f a → R f b → a = b) :
    ∃ θ : Observer X, ∀ f a, R f a → θ (center f) = a := by
  classical
  let S : Submodule ℚ (Scalar X) :=
    { carrier := {f | ∃ a, R f a}
      zero_mem' := ⟨0,hc 0⟩
      add_mem' := by
        rintro f g ⟨a,ha⟩ ⟨b,hb⟩
        exact ⟨_,hadd f g a b ha hb⟩
      smul_mem' := by
        rintro q f ⟨a,ha⟩
        exact ⟨_,hscale q f a ha⟩ }
  have hr : ∀ f : S, ∃ a, R f a := fun f => f.prop
  choose L hL using hr
  let F : S →ₗ[ℚ] ℝ :=
    { toFun := L
      map_add' := fun f g => unique _ _ _ (hL _) (hadd _ _ _ _ (hL f) (hL g))
      map_smul' := fun q f => unique _ _ _ (hL _) (hscale q _ _ (hL f)) }
  obtain ⟨θ,hθ⟩ := F.exists_extend
  have he (f : Scalar X) (a : ℝ) (h : R f a) : θ f = a := by
    let v : S := ⟨f,a,h⟩
    exact (DFunLike.congr_fun hθ v).trans (unique _ _ _ (hL v) h)
  refine ⟨θ,fun f a h => ?_⟩
  have heq : center f = f - (fun _ => f 0) := funext fun x => indicator_of_mem (mem_univ x) _
  rw [heq,map_sub,he _ _ h,he _ _ (hc _),sub_zero]

variable [Fintype X]

theorem moves_observation {K : Type} [Field K] [Algebra ℝ K]
    (A : Chart (univ : Set (X → ℝ)) K) (D : Derivation ℝ K K) (x : X → ℝ) :
    ∃ θ : Observer X, ∀ f g, Moves A D f g → θ (center f) = g x := by
  let R : Scalar X → ℝ → Prop := fun f a => ∃ g, Moves A D f g ∧ g x = a
  have h : ∃ θ : Observer X, ∀ f a, R f a → θ (center f) = a := by
    apply observation_extension
    · exact fun c => ⟨_,(Fixed.const A D c).move,rfl⟩
    · rintro f g _ _ ⟨f',hf,rfl⟩ ⟨g',hg,rfl⟩
      exact ⟨_,hf.add hg,rfl⟩
    · rintro q f _ ⟨f',hf,rfl⟩
      simp only [← Rat.cast_smul_eq_qsmul ℝ]
      exact ⟨_,hf.mul_left (Fixed.const _ _ (q : ℝ)),rfl⟩
    · rintro f _ _ ⟨g,hg,rfl⟩ ⟨g',hg',rfl⟩
      exact hg.same hg' (fun _ _ => rfl) (mem_univ x)
  obtain ⟨θ,hθ⟩ := h
  exact ⟨θ,fun f g h => hθ _ _ ⟨g,h,rfl⟩⟩

omit [Fintype X] in
theorem mixed_observation (curve : ℝ → ℝ → X → ℝ) :
    ∃ θ : Observer X, ∀ f b l r a, SliceJet (fun s t => f (curve s t)) b l r a →
      θ (center f) = a := by
  let R : Scalar X → ℝ → Prop := fun f a =>
    ∃ b l r, SliceJet (fun s t => f (curve s t)) b l r a
  have h : ∃ θ : Observer X, ∀ f a, R f a → θ (center f) = a := by
    apply observation_extension
    · exact fun c => ⟨_,_,_,SliceJet.constant c⟩
    · rintro f g a b ⟨u,l,r,hf⟩ ⟨v,ll,rr,hg⟩
      exact ⟨_,_,_,hf.add hg⟩
    · rintro q f a ⟨b,l,r,hf⟩
      simp only [← Rat.cast_smul_eq_qsmul ℝ]
      let c := (q : ℝ)
      refine ⟨c*b,c*l,c*r,?_,hf.left.const_mul c,hf.right.const_mul c,?_,
        (hf.mixed.const_mul c).congr_of_eventuallyEq ?_⟩
      · change c * f (curve 0 0) = _
        rw [hf.value]
      · filter_upwards [hf.nearbyLeft] with t ht
        exact ht.const_mul c
      · filter_upwards [hf.nearbyLeft] with t ht
        exact (ht.hasDerivAt.const_mul c).deriv
    · rintro f a b ⟨_,_,_,ha⟩ ⟨_,_,_,hb⟩
      exact ha.mixed.unique hb.mixed
  obtain ⟨θ,hθ⟩ := h
  exact ⟨θ,fun f b l r a h => hθ _ _ ⟨_,_,_,h⟩⟩

end MatrixComplexity.Functional
