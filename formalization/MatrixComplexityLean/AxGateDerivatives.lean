import MatrixComplexityLean.GateStationarity
import MatrixComplexityLean.VerificationReverseGradient

/-! # Algebraic variations with nonstationary real inputs -/

noncomputable section
namespace MatrixComplexity.Functional
open Set PreprocessedAttention MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler

variable {X I J : Type} [Fintype X] {U : Set (X → ℝ)} {x₀ : X → ℝ}
  {f g f' g' : Scalar X} {K : Type} [Field K] [Algebra ℝ K]
  {A : Chart U K} {D : Derivation ℝ K K} {θ : Scalar X →ₗ[ℚ] ℝ} {s : ℕ}

theorem Moves.div (hf : Moves A D f f') (hg : Moves A D g g') (hu : U.Nonempty)
    (hn : ∀ x ∈ U, g x ≠ 0) :
    Moves A D (fun x => f x / g x) (fun x => (f' x * g x - f x * g' x) / (g x * g x)) := by
  have hd : On U (fun x => g x * g x) := hg.onDom.mul hg.onDom
  have hh : On U (fun x => f' x * g x - f x * g' x) :=
    (hf.analytic.mul hg.onDom).sub (hf.onDom.mul hg.analytic)
  have hh' (x) (hx : x ∈ U) : g x * g x ≠ 0 := mul_ne_zero (hn x hx) (hn x hx)
  refine ⟨hf.onDom.div hg.onDom hn,hh.div hd hh',?_⟩
  rw [A.div hf.onDom hg.onDom hn hu,D.leibniz_div,hf.change_eq,hg.change_eq,A.div hh hd hh' hu,
    A.mul hg.onDom hg.onDom]
  have h₁ : On U (fun x => f' x * g x) := hf.analytic.mul hg.onDom
  have h₂ : On U (fun x => f x * g' x) := hf.onDom.mul hg.analytic
  rw [A.sub h₁ h₂,A.mul hf.analytic hg.onDom,A.mul hf.onDom hg.analytic]
  simp only [smul_eq_mul]
  ring

theorem Variation.exp_moves (h : Variation A x₀ θ D) (hf : Moves A D f f') :
    Moves A D (fun x => Real.exp (f x))
      (fun x => Real.exp (f x) * (θ (shift U x₀ f) + f' x)) := by
  have he := on_exp hf.onDom
  have hn := A.ne he (fun _ _ => (Real.exp_pos _).ne') ⟨_,h.mem⟩
  have hh := h.rule f hf.onDom
  rw [Chart.defect,hf.change_eq,sub_eq_iff_eq_add,div_eq_iff hn] at hh
  have ha : On U (fun x => θ (shift U x₀ f) + f' x) := (on_const _).add hf.analytic
  exact ⟨he,he.mul ha,by rw [A.mul he ha,A.add (on_const _) hf.analytic,A.const,hh,mul_comm]⟩

theorem Variation.log_moves (h : Variation A x₀ θ D) (hf : Moves A D f f')
    (hp : ∀ x ∈ U, 0 < f x) (ha : On U (fun x => Real.log (f x))) :
    Moves A D (fun x => Real.log (f x))
      (fun x => f' x / f x - θ (shift U x₀ (fun x => Real.log (f x)))) := by
  have hn := fun x hx => (hp x hx).ne'
  have hd : On U (fun x => f' x / f x) := hf.analytic.div hf.onDom hn
  have hh := h.rule _ ha
  rw [Chart.defect,(A.eq_iff (on_exp ha) hf.onDom).mpr (fun _ hx => Real.exp_log (hp _ hx)),
    hf.change_eq,sub_eq_iff_eq_add'] at hh
  refine ⟨ha,hd.sub (on_const _),?_⟩
  rw [A.sub hd (on_const _),A.const,A.div hf.analytic hf.onDom hn ⟨_,h.mem⟩,hh]
  ring

private theorem div_ne_mul : Binary.div ≠ Binary.mul := by
  intro h
  have h' := congrFun (congrFun (congrArg Binary.value h) (1 : ℝ)) (2 : ℝ)
  norm_num [Binary.div,Binary.mul] at h'

private theorem log_ne_exp : Unary.log ≠ Unary.exp := by
  intro h
  have h' := congrFun (congrArg Unary.value h) (0 : ℝ)
  norm_num [Unary.exp,Unary.log] at h'

/-- The change of a forward register takes the same value on any two
points with the same forward inputs. -/
theorem Variation.source_change (h : Variation A x₀ θ D) (P : Source I s)
    (ρ : (X → ℝ) → I → ℝ) (hi : ∀ i, Fixed A D (fun x => ρ x i))
    (hr : ∀ x ∈ U, P.toProgram.StandardRegularAt (ρ x))
    (ha : ∀ i, On U (fun x => P.toProgram.eval (ρ x) i))
    (i : Fin s) :
    ∃ g, Moves A D (fun x => P.toProgram.eval (ρ x) i) g ∧ ∀ x y, ρ x = ρ y → g x = g y := by
  induction P with
  | empty => exact Fin.elim0 i
  | push prev ins ih =>
    have hp := ih (fun x hx => (hr x hx).1) (fun j => ha j.succ)
    choose d hd he using hp
    refine Fin.cases ?_ (fun j => ⟨d j,hd j,he j⟩) i
    cases ins with
    | constant c => exact ⟨_,(Fixed.const A D c).move,fun _ _ _ => rfl⟩
    | input a => exact ⟨_,(hi a).move,fun _ _ _ => rfl⟩
    | add a b => exact ⟨_,(hd a).add (hd b),fun x y e => by simp only [he a x y e,he b x y e]⟩
    | sub a b => exact ⟨_,(hd a).sub (hd b),fun x y e => by simp only [he a x y e,he b x y e]⟩
    | mul a b =>
      exact ⟨_,(hd a).mul (hd b),fun x y e => by simp only [he a x y e,he b x y e,e]⟩
    | div a b =>
      exact ⟨_,(hd a).div (hd b) ⟨_,h.mem⟩
        (fun x hx => ((hr x hx).2.resolve_left div_ne_mul).2),
        fun x y e => by simp only [he a x y e,he b x y e,e]⟩
    | exp a =>
      exact ⟨_,h.exp_moves (hd a),fun x y e => by simp only [he a x y e,e]⟩
    | log a =>
      exact ⟨_,h.log_moves (hd a) (fun x hx => ((hr x hx).2.resolve_left log_ne_exp).2) (ha 0),
        fun x y e => by simp only [he a x y e,e]⟩

/-- If all backward logarithmic defects are zero, the variation is
exactly the ordinary tangent tape applied to the slot variations. -/
theorem Variation.tangent (h : Variation A x₀ θ D) (P : Source I s)
    (ρ d : (X → ℝ) → I → ℝ)
    (hi : ∀ i, Moves A D (fun x => ρ x i) (fun x => d x i))
    (hr : ∀ x ∈ U, P.toProgram.StandardRegularAt (ρ x))
    (ha : ∀ i, On U (fun x => P.toProgram.eval (ρ x) i))
    (ht : ∀ i ∈ expLogTracePorts P, θ (shift U x₀ (fun x => P.toProgram.eval (ρ x) i)) = 0)
    (i : Fin s) : Moves A D (fun x => P.toProgram.eval (ρ x) i)
      (fun x => (P.toProgram.differentialTape (ρ x)).tangents (d x) i) := by
  induction P with
  | empty => exact Fin.elim0 i
  | push prev ins ih =>
    have hp (j : Fin _) : Moves A D (fun x => prev.toProgram.eval (ρ x) j)
        (fun x => (prev.toProgram.differentialTape (ρ x)).tangents (d x) j) := by
      refine ih (fun x hx => (hr x hx).1) (fun a => ha a.succ) ?_ j
      intro a hm
      apply ht a.succ
      rw [expLogTracePorts]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,hm,rfl⟩)
    refine Fin.cases ?_ hp i
    let v (x) := prev.toProgram.eval (ρ x)
    let w (x) := (prev.toProgram.differentialTape (ρ x)).tangents (d x)
    cases ins with
    | constant c => exact (Fixed.const A D c).move
    | input a => exact hi a
    | add a b =>
      refine ((hp a).add (hp b)).congr h.isOpen (fun _ _ => rfl) ?_
      intro x _
      change w x a + w x b = 1*w x a + 1*w x b
      ring
    | sub a b =>
      refine ((hp a).sub (hp b)).congr h.isOpen (fun _ _ => rfl) ?_
      intro x _
      change w x a - w x b = 1*w x a + (-1)*w x b
      ring
    | mul a b =>
      refine ((hp a).mul (hp b)).congr h.isOpen (fun _ _ => rfl) ?_
      intro x _
      change v x a * w x b + v x b * w x a = v x b * w x a + v x a * w x b
      ring
    | div a b =>
      have hn (x) (hx : x ∈ U) : v x b ≠ 0 := ((hr x hx).2.resolve_left div_ne_mul).2
      refine ((hp a).div (hp b) ⟨_,h.mem⟩ hn).congr h.isOpen (fun _ _ => rfl) ?_
      intro x hx
      change (w x a * v x b - v x a * w x b) / (v x b * v x b) =
        (v x b)⁻¹ * w x a + (-v x a / v x b ^ 2) * w x b
      field_simp [hn x hx]
      <;> ring
    | exp a =>
      have hz : θ (shift U x₀ (fun x => v x a)) = 0 :=
        ht a.succ (by simp [expLogTracePorts,gateTracePorts])
      refine (h.exp_moves (hp a)).congr h.isOpen (fun _ _ => rfl) ?_
      intro x hx
      change Real.exp (v x a) * (θ (shift U x₀ (fun x => v x a)) + w x a) =
        Real.exp (v x a) * w x a
      rw [hz,zero_add]
    | log a =>
      have hz : θ (shift U x₀ (fun x => Real.log (v x a))) = 0 :=
        ht 0 (by simp [expLogTracePorts,gateTracePorts])
      refine (h.log_moves (hp a) (fun x hx => ((hr x hx).2.resolve_left log_ne_exp).2)
        (ha 0)).congr h.isOpen (fun _ _ => rfl) ?_
      intro x hx
      change w x a / v x a - θ (shift U x₀ (fun x => Real.log (v x a))) =
        (v x a)⁻¹ * w x a
      rw [hz,sub_zero,div_eq_mul_inv,mul_comm]

end MatrixComplexity.Functional
