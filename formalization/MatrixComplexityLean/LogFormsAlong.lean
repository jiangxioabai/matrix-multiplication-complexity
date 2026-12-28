import MatrixComplexityLean.LogFormsAnalytic
import Mathlib.Analysis.Calculus.MeanValue

/-! # Directional derivatives on the analytic function ring -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open Set Filter
open scoped Topology Classical
variable {X : Type} [Fintype X] {U : Set (X → ℝ)} {x₀ : X → ℝ} {f g : Scalar X}

def along (w : X → ℝ) (f : Scalar X) (x : X → ℝ) := fderiv ℝ f x w

variable (w : X → ℝ)

theorem along_on (h : On U f) : On U (along w f) := fun x hx =>
  ((ContinuousLinearMap.apply ℝ ℝ w).analyticAt _).comp (h x hx).fderiv

def slope (w : X → ℝ) (v : Functions U) := restrict U (along w (rep v))

theorem slope_eval (ho : IsOpen U) (hf : On U f) :
    slope w (restrict U f) = restrict U (along w f) := by
  refine (restrict_eq (along_on w (regular _)) (along_on w hf)).mpr ?_
  intro x hx
  have h : rep (restrict U f) =ᶠ[𝓝 x] f := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact (rep_eq _ ⟨y,hy⟩).trans (restrict_eval hf _)
  exact DFunLike.congr_fun (h.fderiv_eq (𝕜:=ℝ)) w

theorem slope_const (ho : IsOpen U) (a : ℝ) :
    slope w (algebraMap ℝ (Functions U) a) = 0 := by
  rw [← restrict_const,slope_eval _ ho (on_const a)]
  have e : along w (fun _ => a) = fun _ => 0 := by funext x; simp [along]
  rw [e,restrict_const,map_zero]

theorem slope_add (ho : IsOpen U) (v u : Functions U) :
    slope w (v+u) = slope w v + slope w u := by
  rw [← restrict_rep v,← restrict_rep u,← restrict_add (regular _) (regular _),
    slope_eval _ ho (show On U (fun x => rep v x + rep u x) from (regular v).add (regular u)),slope_eval _ ho (regular v),
    slope_eval _ ho (regular u),← restrict_add (along_on _ (regular _)) (along_on _ (regular _))]
  refine (restrict_eq (along_on _ ((regular v).add (regular u)))
    ((along_on _ (regular v)).add (along_on _ (regular u)))).mpr ?_
  intro x hx
  exact DFunLike.congr_fun (((regular v x hx).differentiableAt.hasFDerivAt.add
    (regular u x hx).differentiableAt.hasFDerivAt).fderiv) w

theorem slope_mul (ho : IsOpen U) (v u : Functions U) :
    slope w (v*u) = v*slope w u + u*slope w v := by
  have h₁ := regular v
  have h₂ := regular u
  rw [← restrict_rep v,← restrict_rep u,← restrict_mul h₁ h₂,
    slope_eval _ ho (h₁.mul h₂),slope_eval _ ho h₁,slope_eval _ ho h₂,
    ← restrict_mul h₁ (along_on _ h₂),← restrict_mul h₂ (along_on _ h₁),
    ← restrict_add (h₁.mul (along_on _ h₂)) (h₂.mul (along_on _ h₁))]
  refine (restrict_eq (along_on _ (h₁.mul h₂))
    ((h₁.mul (along_on _ h₂)).add (h₂.mul (along_on _ h₁)))).mpr ?_
  intro x hx
  exact DFunLike.congr_fun (((h₁ x hx).differentiableAt.hasFDerivAt.fun_mul
    (h₂ x hx).differentiableAt.hasFDerivAt).fderiv) w

def direction (ho : IsOpen U) (w : X → ℝ) : Derivation ℤ (Functions U) (Functions U) :=
  let d : Functions U →+ Functions U := {
    toFun := slope w
    map_zero' := by simpa using slope_const w ho 0
    map_add' := slope_add w ho }
  Derivation.mk' d.toIntLinearMap (slope_mul w ho)

theorem applied (ho : IsOpen U) (hf : On U f) :
    direction ho w (restrict U f) = restrict U (along w f) := slope_eval w ho hf

end MatrixComplexity.Functional.LogForms
