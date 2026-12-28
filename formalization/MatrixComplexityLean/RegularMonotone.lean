import MatrixComplexityLean.RegularGeneric
import Mathlib.Analysis.Calculus.Monotone

/-! # One-dimensional monotone restrictions and differentiability -/

noncomputable section
namespace MatrixComplexity.Tame.Regular

open FirstOrder MatrixProductVerification AnalyticRank Set Filter
open scoped Topology ContDiff

variable {L : Language.{0,0}} [L.Structure ℝ] {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

open MeasureTheory

def ScalarDef (L : Language.{0,0}) [L.Structure ℝ] (f : ℝ → ℝ) :=
  Fn L fun x : Vec Unit => f (x ())

theorem ScalarDef.compose {f : ℝ → ℝ} (hf : ScalarDef L f)
    {g : Vec X → ℝ} (hg : Fn L g) : Fn L fun x => f (g x) :=
  bind (a:=fun x _ => g x) (f:=fun t : Vec Unit => f (t ())) hf (fun _ => hg)

theorem mono_point {g : ℝ → ℝ} {W : Set ℝ} (hw : IsOpen W) (hn : W.Nonempty)
    (hg : MonotoneOn g W) : ∃ x ∈ W, DifferentiableAt ℝ g x := by
  obtain ⟨x,hx,h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hw.measure_pos volume hn).ne' (hg.ae_differentiableWithinAt hw.measurableSet)
  exact ⟨x,hx,h.differentiableAt (hw.mem_nhds hx)⟩

theorem scalar_point (F : ExpField L) (o : OMinimal L)
    {f : ℝ → ℝ} (hf : ScalarDef L f) {U : Set ℝ} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ x ∈ U, DifferentiableAt ℝ f x := by
  let P (k : Bool × ℕ) (x : Vec Unit) :=
    ∀ t ∈ Ioo 0 (step k.2), (f (x ()) ≤ f (x () + t) ↔ k.1 = true)
  have hp (k : Bool × ℕ) : Form L (P k) := by
    apply allR
    have hx := coord L (X:=Unit ⊕ Unit) (.inl ())
    have ht := coord L (X:=Unit ⊕ Unit) (.inr ())
    apply Form.imp
    · exact (smaller F (val L 0) ht).and (smaller F ht (val L (step k.2)))
    have h := leq F (hf.compose hx) (hf.compose (plus F hx ht))
    cases hk : k.1
    · exact h.neg.iff_of fun _ => by simp [hk]
    · exact h.iff_of fun _ => by simp [hk]
  have he (x : Vec Unit) (_ : x () ∈ U) : ∃ k, P k x := by
    have hd := leq F (val L (f (x ()))) (hf.compose (plus F (val L (x ())) (coord L ())))
    rcases o.stabilizes {t | f (x ()) ≤ f (x () + t)} hd with h|h
    · obtain ⟨n,h'⟩ := short h
      exact ⟨(true,n),fun t ht => iff_of_true (h' t ht) rfl⟩
    · obtain ⟨n,h'⟩ := short h
      exact ⟨(false,n),fun t ht => iff_of_false (h' t ht) (by simp)⟩
  obtain ⟨a,ha⟩ := hn
  obtain ⟨k,V,hV,⟨x,hx⟩,hs,h⟩ := (homogeneous F o Unit).cover P hp
    (ho.preimage (continuous_apply ())) ⟨fun _ => a,ha⟩ he
  let W := (fun t : ℝ => fun _ : Unit => t) ⁻¹' V ∩ Metric.ball (x ()) (step k.2/2)
  have hw : IsOpen W := (hV.preimage (continuous_pi (fun _ => continuous_id))).inter Metric.isOpen_ball
  have hm : W.Nonempty := ⟨x (),by simpa using hx,Metric.mem_ball_self (half_pos (step_pos _))⟩
  have hu : W ⊆ U := fun _ hy => hs hy.1
  have hd (y z : ℝ) (hy : y ∈ W) (hz : z ∈ W) (he : y < z) : f y ≤ f z ↔ k.1 = true := by
    have h1 := hy.2
    have h2 := hz.2
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at h1 h2
    have ht : z-y ∈ Ioo 0 (step k.2) := ⟨by linarith,by linarith⟩
    simpa only [add_sub_cancel] using h _ hy.1 (z-y) ht
  by_cases hk : k.1 = true
  · have hm' : MonotoneOn f W := by
      intro y hy z hz he
      rcases he.eq_or_lt with rfl|he'
      · exact le_rfl
      exact (hd _ _ hy hz he').mpr hk
    obtain ⟨t,ht,hf'⟩ := mono_point hw hm hm'
    exact ⟨t,hu ht,hf'⟩
  · have hm' : MonotoneOn (-f) W := by
      intro y hy z hz he
      rcases he.eq_or_lt with rfl|he'
      · exact le_rfl
      exact neg_le_neg (lt_of_not_ge (mt (hd _ _ hy hz he').mp hk)).le
    obtain ⟨t,ht,hf'⟩ := mono_point hw hm hm'
    exact ⟨t,hu ht,differentiableAt_neg_iff.mp hf'⟩

end MatrixComplexity.Tame.Regular
