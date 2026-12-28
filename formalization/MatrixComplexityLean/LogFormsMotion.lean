import MatrixComplexityLean.LogFormsAlong

/-! # Ordinary derivatives of constants, coordinates and exponentials -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open Set Filter
open scoped Topology Classical
variable {X : Type} [Fintype X] {U : Set (X → ℝ)} {x₀ : X → ℝ} {f g : Scalar X}

variable (w : X → ℝ)

theorem input (ho : IsOpen U) (i : X) :
    direction ho w (restrict U (fun x => x i)) = algebraMap ℝ (Functions U) (w i) := by
  have h : along w (fun x => x i) = fun _ => w i := by
    funext x
    exact DFunLike.congr_fun ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : X => ℝ)
      i).hasFDerivAt (x:=x)).fderiv w
  rw [applied _ ho (on_input i),h,restrict_const]

theorem exp_rule (ho : IsOpen U) (hf : On U f) :
    direction ho w (restrict U (fun x => Real.exp (f x))) =
    restrict U (fun x => Real.exp (f x)) * direction ho w (restrict U f) := by
  rw [applied _ ho (on_exp hf),applied _ ho hf,← restrict_mul (on_exp hf) (along_on w hf)]
  refine (restrict_eq (along_on _ (on_exp hf)) ((on_exp hf).mul (along_on _ hf))).mpr ?_
  intro x hx
  exact DFunLike.congr_fun ((hf x hx).differentiableAt.hasFDerivAt.exp.fderiv) w

theorem move_exp (ho : IsOpen U) (hc : IsPreconnected U) (hx : x₀ ∈ U)
    (v : centeredSpace U x₀) (hv : v ≠ 0) :
    ∃ w, direction ho w (restrict U (fun x => Real.exp (v.val x))) ≠ 0 := by
  let g : Scalar X := fun x => Real.exp (v.val x)
  have hg : On U g := on_exp v.property.1
  by_contra! hn
  have he : EqOn (fderiv ℝ g) 0 U := by
    intro x h
    apply ContinuousLinearMap.ext
    intro w
    have e : restrict U (along w g) = 0 := (applied w ho hg).symm.trans (hn w)
    exact (restrict_eval (along_on w hg) (⟨x,h⟩ : U)).symm.trans
      (congrArg (fun p : Functions U => p.val ⟨x,h⟩) e)
  apply hv
  apply Subtype.ext
  funext x
  by_cases e : x ∈ U
  · exact (Real.exp_injective (ho.is_const_of_fderiv_eq_zero hc
      (fun y hy => (hg y hy).differentiableAt.differentiableWithinAt) he e hx)).trans v.property.2.1
  exact v.property.2.2 x e

end MatrixComplexity.Functional.LogForms
