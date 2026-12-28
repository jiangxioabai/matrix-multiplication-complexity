import MatrixComplexityLean.SeedPriceNormal

/-! # A nonvanishing minor makes the restricted graph map regular almost everywhere -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Accounting
open Deck Geometry
variable [Fintype I] [Fintype J]
variable {L : MapV ℝ (XYZ p d q) I} {u : XY p d q → ℝ}

theorem analytic_slope (v : XY p d q → ℝ) (x : XY p d q → ℝ) :
    AnalyticAt ℝ (fun z => slope L z v) x := by
  have ha : AnalyticAt ℝ (fun z => base (jacobian z) v) x := by
    apply analyticAt_pi_iff.mpr
    rintro (i|i)
    · exact analyticAt_const
    exact Finset.analyticAt_fun_sum Finset.univ fun k _ =>
      ((analytic_proj (.inl (i.1,k)) x).fun_mul analyticAt_const).fun_add
        (analyticAt_const.fun_mul (analytic_proj (.inr (k,i.2)) x))
  exact ((LinearMap.toContinuousLinearMap L).analyticAt _).comp ha

theorem regular (h : Function.Surjective L) (hs : size I ≤ 2*d) :
    ∀ᵐ x : XY p d q → ℝ, Function.Surjective (slope L x) := by
  obtain ⟨z,hz⟩ := somewhere h hs
  choose v hv using fun i => hz (basisV ℝ i)
  let M (x : XY p d q → ℝ) : Matrix I I ℝ :=
    Matrix.of fun i j => slope L x (v j) i
  have ha : AnalyticOnNhd ℝ (fun x => (M x).det) univ := by
    intro x _
    simp_rw [Matrix.det_apply']
    exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
      (Finset.analyticAt_fun_prod _ fun i _ =>
        analyticAt_pi_iff.mp (analytic_slope (L:=L) (v i) x) (σ i))
  have he : M z = 1 := by
    ext i j
    simp [M,hv,basisV,Matrix.one_apply,eq_comm]
  filter_upwards [Stability.persistent (fun x => (M x).det)] with x hx
  have hd : (M x).det ≠ 0 := by
    intro h₀
    have hb : AnalyticOnNhd ℝ (fun _ : XY p d q → ℝ => (0:ℝ)) univ :=
      fun _ _ => analyticAt_const
    have ht := ha.eqOn_of_preconnected_of_eventuallyEq hb isPreconnected_univ (mem_univ x)
      (hx (ha _ (mem_univ _)) h₀) (mem_univ z)
    simp [he] at ht
  have hm := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det (M x)).mpr (isUnit_iff_ne_zero.mpr hd))
  intro y
  obtain ⟨w,rfl⟩ := hm y
  refine ⟨∑ i, w i • v i,?_⟩
  rw [map_sum]
  funext i
  simp [Matrix.mulVec,dotProduct,M,Finset.sum_apply,mul_comm]

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
