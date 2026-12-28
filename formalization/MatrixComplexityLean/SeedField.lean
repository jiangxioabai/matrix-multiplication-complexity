import MatrixComplexityLean.SeedSlide
import MatrixComplexityLean.SeedCompact

/-! # A deformation fixing a lower level of an analytic function -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

namespace Link

variable {R b c t : ℝ} {x y z g : I → ℝ}

variable {f : (I → ℝ) → ℝ}

def grad (f : (I → ℝ) → ℝ) (x : I → ℝ) (i : I) := fderiv ℝ f x (basisV ℝ i)

theorem grad_pair (f : (I → ℝ) → ℝ) (x v : I → ℝ) :
    dp (grad f x) v = fderiv ℝ f x v := by
  conv_rhs => rw [← ext_sum v,map_sum]
  rw [dp_comm]
  exact Finset.sum_congr rfl fun i _ => (map_smul (fderiv ℝ f x) _ _).symm

theorem grad_cont (hf : AnalyticAt ℝ f x) : ContinuousAt (grad f) x :=
  continuousAt_pi.mpr fun i => hf.fderiv.continuousAt.clm_apply continuousAt_const

def flow (R b t : ℝ) (f : (I → ℝ) → ℝ) (x : I → ℝ) :=
  slip R t x (speed R (f x - b) x (grad f x))

theorem flow_fixed (R b t : ℝ) (hx : f x=b) : flow R b t f x=x := by
  simp [flow,hx,speed,slip]

theorem speed_cont (R b : ℝ) (hf : AnalyticAt ℝ f x) :
    ContinuousAt (fun y => speed R (f y-b) y (grad f y)) x := by
  have hg := grad_cont hf
  have he := hf.continuousAt
  have hd : ContinuousAt (fun y => dp y (grad f y)) x := by
    have ha : Continuous (fun y : (I → ℝ) × (I → ℝ) => dp y.1 y.2) := by unfold dp; fun_prop
    exact ha.continuousAt.comp (continuousAt_id.prodMk_nhds hg)
  unfold speed dir
  fun_prop

theorem flow_cont (hR : 0 < R) (b t : ℝ) (hf : AnalyticAt ℝ f x) :
    ContinuousAt (flow R b t f) x := by
  have h := speed_cont R b hf
  let g := fun y => speed R (f y-b) y (grad f y)
  have he : ContinuousAt (fun y => dp (g y) (g y)) x := by
    have hd : Continuous (fun y : I → ℝ => dp y y) := by unfold dp; fun_prop
    exact hd.continuousAt.comp h
  have hd : 0 < 1+t^2*dp (g x) (g x)/R :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg (sq_nonneg _) (pos _)) hR.le)
  exact ((continuousAt_const.add ((continuousAt_const.mul he).div_const R)).inv₀ hd.ne').smul
    (continuousAt_id.add ((show ContinuousAt (fun _ => t) x from continuousAt_const).smul h))

theorem flow_tangent (hR : 0 < R) (b : ℝ) (hf : AnalyticAt ℝ f x) :
    let v := speed R (f x-b) x (grad f x)
    let l := 𝓝 x ×ˢ puncture
    ∃ a : (I → ℝ) × ℝ → I → ℝ, Tendsto a l (𝓝 v) ∧
      ∀ y, flow R b y.2 f y.1 = y.1 + y.2 • a y := by
  let v := fun y => speed R (f y-b) y (grad f y)
  let l := 𝓝 x ×ˢ puncture
  have ht : Tendsto Prod.snd l (𝓝 0) :=
    (show Tendsto Prod.snd l puncture from tendsto_snd).mono_right nhdsWithin_le_nhds
  have hv : Tendsto (fun y => v y.1) l (𝓝 (v x)) := (speed_cont R b hf).tendsto.comp tendsto_fst
  have hx : Tendsto Prod.fst l (𝓝 x) := tendsto_fst
  have he : Continuous (fun y : I → ℝ => dp y y) := by unfold dp; fun_prop
  have hu := (he.tendsto _).comp hv
  refine ⟨fun y => (1+y.2^2*dp (v y.1) (v y.1)/R)⁻¹ •
    (v y.1-(y.2*dp (v y.1) (v y.1)/R) • y.1),?_,fun _ => slip_eq _ _ _ _ hR⟩
  have hh := (((tendsto_const_nhds (x:=(1:ℝ))).add (((ht.pow 2).mul hu).div_const R)).inv₀
    (by simp)).smul (hv.sub (((ht.mul hu).div_const R).smul hx))
  simpa [Function.comp_def] using hh

end Link

end MatrixComplexity.LimitedRandomness
