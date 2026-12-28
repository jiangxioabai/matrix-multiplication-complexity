import MatrixComplexityLean.LogFormsChart
import MatrixComplexityLean.LogFormsPrescribe

/-! # The independent family attached to a real analytic chart -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open Set Filter
open scoped Topology Classical
variable {X : Type} [Fintype X] {U : Set (X → ℝ)} {x₀ : X → ℝ} {f g : Scalar X}
variable {K : Type} [Field K] [Algebra ℝ K] {A : Chart U K} [CharZero K]

def asFamily (h : RegularChart A x₀) (hx : x₀ ∈ U) : Family ℝ K (centeredSpace U x₀) where
  x v := A.val v.val
  y v := A.val (fun x => Real.exp (v.val x))
  nonzero v := A.ne (on_exp v.property.1) (fun _ _ => (Real.exp_pos _).ne') ⟨_,hx⟩
  defect D :=
    let B : centeredSpace U x₀ →+ K :=
      { toFun := fun v => A.defect D v.val
        map_zero' := A.defect_const D 0
        map_add' := fun v w => A.defect_add ⟨_,hx⟩ D v.property.1 w.property.1 }
    { B with map_smul' := fun q v => map_rat_smul B q v }
  eval _ _ := rfl
  move := by
    intro v hv
    obtain ⟨D,hD,he⟩ := h.moving v hv
    exact ⟨D,he,fun w => hD w.val w.property.1⟩

theorem defect_shift (ho : IsOpen U) (hx : x₀ ∈ U) (A : Chart U K) (D : Derivation ℝ K K)
    (hf : On U f) : A.defect D f = A.defect D (shift U x₀ f) := by
  have hv := (shift_mem ho hx hf).1
  have hh := A.defect_congr D hf (hv.add (on_const (f x₀)))
    (fun x hx' => by
      change f x = shift U x₀ f x + f x₀
      rw [shift_apply hx',sub_add_cancel])
  exact hh.trans ((A.defect_add ⟨_,hx⟩ D hv (on_const (f x₀))).trans
    (by rw [A.defect_const,add_zero]))

theorem real_family [IsAlgClosed K] {I : Type} (ho : IsOpen U) (hx : x₀ ∈ U)
    (h : RegularChart A x₀) {b : I → Scalar X} (hb : ∀ i, On U (b i))
    (hi : LinearIndependent ℚ (fun i => shift U x₀ (b i))) (y : I → K) :
    ∃ D : Derivation ℝ K K, ∀ i, A.defect D (b i) = y i := by
  let v : I → centeredSpace U x₀ := fun i => ⟨_,shift_mem ho hx (hb i)⟩
  have hv : LinearIndependent ℚ v := by
    rw [linearIndependent_iff']
    intro s c hc
    apply linearIndependent_iff'.mp hi s c
    have he := congrArg (centeredSpace U x₀).subtype hc
    rw [map_sum,map_zero] at he
    simp only [map_smul] at he
    exact he
  obtain ⟨D,hD⟩ := (asFamily h hx).prescribe hv y
  exact ⟨D,fun i => (defect_shift ho hx A D (hb i)).trans (hD i)⟩

end MatrixComplexity.Functional.LogForms
