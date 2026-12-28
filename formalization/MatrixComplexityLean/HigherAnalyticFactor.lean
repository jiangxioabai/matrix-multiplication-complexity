import MatrixComplexityLean.HigherPivot

/-! # Analytic factorization at an input of maximal rank -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


namespace Flatten

open Matrix
variable {u v c : ℕ} [Fintype X] {b : Data X} {A : Data X → Block u v}

def Regular (A : Data X → Block u v) (b : Data X) :=
  ∀ i j, AnalyticAt ℝ (fun x => A x i j) b

theorem fixed (M : Block u v) : Regular (fun _ => M) b := fun _ _ => analyticAt_const

theorem Regular.mul {B : Data X → Block v c} (h : Regular A b) (g : Regular B b) :
    Regular (fun x => A x * B x) b := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (h i k).fun_mul (g k j)

theorem Regular.add {B : Data X → Block u v} (h : Regular A b) (g : Regular B b) :
    Regular (fun x => A x + B x) b :=
  fun i j => (h i j).fun_add (g i j)

theorem Regular.det {S : Data X → Block c c} (h : Regular S b) :
    AnalyticAt ℝ (fun x => (S x).det) b := by
  simp_rw [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ =>
    analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun i _ => h (σ i) i)

theorem Regular.adj {S : Data X → Block c c} (h : Regular S b) :
    Regular (fun x => (S x).adjugate) b := by
  intro i j
  simp only [Matrix.adjugate_apply]
  apply Regular.det
  intro k l
  simp only [Matrix.updateRow_apply]
  by_cases h' : k=j
  · simp only [h',if_true]
    exact analyticAt_const
  · simp only [h',if_false]
    exact h k l

theorem Regular.inverse {S : Data X → Block c c} (h : Regular S b) (h₀ : (S b).det ≠ 0) :
    Regular (fun x => (S x)⁻¹) b := by
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,smul_eq_mul]
  exact (h.det.inv h₀).fun_mul (h.adj i j)

theorem factor_chart (h : Regular A b) (hc : (A b).rank = c) (hh : ∀ x, (A x).rank ≤ c) :
    ∃ (U : Data X → Block u c) (V : Data X → Block c v), Regular U b ∧ Regular V b ∧
      A =ᶠ[𝓝 b] (fun x => U x * V x) := by
  obtain ⟨P,Q,hp⟩ := pivot _ hc
  have hu := h.mul (fixed Q)
  have hs := (fixed P).mul hu
  have hd : (P*(A b*Q)).det ≠ 0 := by simp [hp]
  refine ⟨_,_,hu,(hs.inverse hd).mul ((fixed P).mul h),?_⟩
  filter_upwards [hs.det.continuousAt.eventually_ne hd] with x hx
  exact factor _ P Q (hh x) (isUnit_iff_ne_zero.mpr hx)

end Flatten

end MatrixComplexity.TensorAttention
