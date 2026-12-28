import MatrixComplexityLean.AxDifferentials
import MatrixComplexityLean.PreprocessedGateLift

/-!
# Algebraic variations of the analytic wires

The output of a regular straight-line program is stationary whenever
the rational functional vanishes on every exp input and log output.
Combining this with a formula for a second expression of the same
output lets us extract dependencies without computing derivatives by
a new circuit.
-/

noncomputable section

namespace MatrixComplexity.Functional

open Set PreprocessedAttention MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler

variable {X I J : Type} [Fintype X] {U : Set (X → ℝ)} {x₀ : X → ℝ}
  {f g f' g' : Scalar X} {K : Type} [Field K] [Algebra ℝ K]
  {A : Chart U K} {D : Derivation ℝ K K} {θ : Scalar X →ₗ[ℚ] ℝ}

structure Variation (A : Chart U K) (x₀ : X → ℝ) (θ : Scalar X →ₗ[ℚ] ℝ)
    (D : Derivation ℝ K K) : Prop where
  isOpen : IsOpen U
  mem : x₀ ∈ U
  input : ∀ i, D (A.val (fun x => x i)) = 0
  rule : ∀ f, On U f → A.defect D f = algebraMap ℝ K (θ (shift U x₀ f))

structure Fixed (A : Chart U K) (D : Derivation ℝ K K) (f : Scalar X) : Prop where
  onDom : On U f
  stationary : D (A.val f) = 0

structure Moves (A : Chart U K) (D : Derivation ℝ K K) (f g : Scalar X) : Prop where
  onDom : On U f
  analytic : On U g
  change_eq : D (A.val f) = A.val g

theorem Chart.total (A : Chart U K) [Fintype I] {p : I → Scalar X}
    (hp : ∀ i, On U (p i)) : A.val (fun x => ∑ i, p i x) = ∑ i, A.val (p i) := by
  classical
  suffices ∀ t : Finset I, A.val (fun x => ∑ i ∈ t, p i x) = ∑ i ∈ t, A.val (p i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simp [A.const]
  | @insert i s hi ih =>
    have hs : On U (fun x => ∑ j ∈ s, p j x) :=
      fun x hx => Finset.analyticAt_fun_sum _ fun j _ => hp j x hx
    simp only [Finset.sum_insert hi,A.add (hp i) hs,ih]

theorem Fixed.const (A : Chart U K) (D : Derivation ℝ K K) (c : ℝ) :
    Fixed A D (fun _ => c) :=
  ⟨on_const _,by rw [A.const,D.map_algebraMap]⟩

theorem Fixed.move (hf : Fixed A D f) : Moves A D f (fun _ => 0) :=
  ⟨hf.onDom,on_const _,by rw [hf.stationary,A.const,map_zero]⟩

theorem Fixed.add (hf : Fixed A D f) (hg : Fixed A D g) : Fixed A D (fun x => f x + g x) :=
  ⟨hf.onDom.add hg.onDom,by rw [A.add hf.onDom hg.onDom,D.map_add,hf.stationary,hg.stationary,add_zero]⟩

theorem Fixed.sub (hf : Fixed A D f) (hg : Fixed A D g) : Fixed A D (fun x => f x - g x) :=
  ⟨hf.onDom.sub hg.onDom,by rw [A.sub hf.onDom hg.onDom,D.map_sub,hf.stationary,hg.stationary,sub_zero]⟩

theorem Fixed.mul (hf : Fixed A D f) (hg : Fixed A D g) : Fixed A D (fun x => f x * g x) :=
  ⟨hf.onDom.mul hg.onDom,by
    rw [A.mul hf.onDom hg.onDom,D.leibniz,hf.stationary,hg.stationary,smul_zero,smul_zero,add_zero]⟩

theorem Fixed.div (hf : Fixed A D f) (hg : Fixed A D g) (hn : ∀ x ∈ U, g x ≠ 0)
    (hu : U.Nonempty) : Fixed A D (fun x => f x / g x) :=
  ⟨hf.onDom.div hg.onDom hn,by
    rw [A.div hf.onDom hg.onDom hn hu,D.leibniz_div,hf.stationary,hg.stationary]
    simp⟩

theorem Fixed.congr (hf : Fixed A D f) (ho : IsOpen U) (h : EqOn f g U) : Fixed A D g := by
  have hg := AnalyticOnNhd.congr ho hf.onDom h
  exact ⟨hg,by rw [← (A.eq_iff hf.onDom hg).mpr h,hf.stationary]⟩

theorem Fixed.total [Fintype I] {p : I → Scalar X} (hp : ∀ i, Fixed A D (p i)) :
    Fixed A D (fun x => ∑ i, p i x) := by
  refine ⟨fun x hx => Finset.analyticAt_fun_sum _ (fun i _ => (hp i).onDom x hx),?_⟩
  rw [A.total (fun i => (hp i).onDom),map_sum]
  exact Finset.sum_eq_zero fun i _ => (hp i).stationary

theorem Moves.add (hf : Moves A D f f') (hg : Moves A D g g') :
    Moves A D (fun x => f x + g x) (fun x => f' x + g' x) :=
  ⟨hf.onDom.add hg.onDom,hf.analytic.add hg.analytic,by
    rw [A.add hf.onDom hg.onDom,D.map_add,hf.change_eq,hg.change_eq,A.add hf.analytic hg.analytic]⟩

theorem Moves.sub (hf : Moves A D f f') (hg : Moves A D g g') :
    Moves A D (fun x => f x - g x) (fun x => f' x - g' x) :=
  ⟨hf.onDom.sub hg.onDom,hf.analytic.sub hg.analytic,by
    rw [A.sub hf.onDom hg.onDom,D.map_sub,hf.change_eq,hg.change_eq,A.sub hf.analytic hg.analytic]⟩

theorem Moves.mul (hf : Moves A D f f') (hg : Moves A D g g') :
    Moves A D (fun x => f x * g x) (fun x => f x * g' x + g x * f' x) :=
  ⟨hf.onDom.mul hg.onDom,(hf.onDom.mul hg.analytic).add (hg.onDom.mul hf.analytic),by
    rw [A.mul hf.onDom hg.onDom,D.leibniz,hf.change_eq,hg.change_eq,
      A.add (hf.onDom.mul hg.analytic) (hg.onDom.mul hf.analytic),
      A.mul hf.onDom hg.analytic,A.mul hg.onDom hf.analytic]; rfl⟩

theorem Moves.mul_left (hg : Moves A D g g') (hf : Fixed A D f) :
    Moves A D (fun x => f x * g x) (fun x => f x * g' x) :=
  ⟨hf.onDom.mul hg.onDom,hf.onDom.mul hg.analytic,by
    rw [A.mul hf.onDom hg.onDom,D.leibniz,hf.stationary,hg.change_eq,
      smul_zero,add_zero,A.mul hf.onDom hg.analytic]; rfl⟩

theorem Moves.total [Fintype I] {p q : I → Scalar X} (hp : ∀ i, Moves A D (p i) (q i)) :
    Moves A D (fun x => ∑ i, p i x) (fun x => ∑ i, q i x) := by
  refine ⟨fun x hx => Finset.analyticAt_fun_sum _ (fun i _ => (hp i).onDom x hx),
    fun x hx => Finset.analyticAt_fun_sum _ (fun i _ => (hp i).analytic x hx),?_⟩
  rw [A.total (fun i => (hp i).onDom),map_sum,A.total (fun i => (hp i).analytic)]
  exact Finset.sum_congr rfl fun i _ => (hp i).change_eq

theorem Moves.same (hf : Moves A D f f') (hg : Moves A D g g') (h : EqOn f g U) :
    EqOn f' g' U :=
  (A.eq_iff hf.analytic hg.analytic).mp (by
    rw [← hf.change_eq,← hg.change_eq,(A.eq_iff hf.onDom hg.onDom).mpr h])

theorem Moves.congr (hf : Moves A D f f') (ho : IsOpen U)
    (h : EqOn f g U) (h' : EqOn f' g' U) : Moves A D g g' := by
  have hg := AnalyticOnNhd.congr ho hf.onDom h
  have hg' := AnalyticOnNhd.congr ho hf.analytic h'
  exact ⟨hg,hg',by rw [← (A.eq_iff hf.onDom hg).mpr h,
    ← (A.eq_iff hf.analytic hg').mpr h',hf.change_eq]⟩

theorem Variation.coord (h : Variation A x₀ θ D) (i : X) : Fixed A D (fun x => x i) :=
  ⟨on_input i,h.input i⟩

theorem Variation.exp (h : Variation A x₀ θ D) (hf : Fixed A D f) :
    Moves A D (fun x => Real.exp (f x)) (fun x => θ (shift U x₀ f) * Real.exp (f x)) := by
  have he := on_exp hf.onDom
  have hn := A.ne he (fun _ _ => (Real.exp_pos _).ne') ⟨_,h.mem⟩
  have hh := h.rule f hf.onDom
  rw [Chart.defect,hf.stationary,sub_zero,div_eq_iff hn] at hh
  exact ⟨he,(on_const _).mul he,by rw [A.mul (on_const _) he,A.const,hh]⟩

theorem Variation.exp_fixed (h : Variation A x₀ θ D) (hf : Fixed A D f)
    (ht : θ (shift U x₀ f) = 0) : Fixed A D (fun x => Real.exp (f x)) := by
  have m := h.exp hf
  refine ⟨m.onDom,?_⟩
  rw [m.change_eq]
  simp [ht,A.const]

theorem Variation.log_fixed (h : Variation A x₀ θ D) (hf : Fixed A D f)
    (hp : ∀ x ∈ U, 0 < f x) (ha : On U (fun x => Real.log (f x)))
    (ht : θ (shift U x₀ (fun x => Real.log (f x))) = 0) :
    Fixed A D (fun x => Real.log (f x)) := by
  have hh := h.rule _ ha
  rw [Chart.defect,(A.eq_iff (on_exp ha) hf.onDom).mpr (fun _ hx => Real.exp_log (hp _ hx)),
    hf.stationary,zero_div,ht,map_zero,zero_sub,neg_eq_zero] at hh
  exact ⟨ha,hh⟩

end MatrixComplexity.Functional
