import MatrixComplexityLean.HigherAnalyticFactor

/-! # Directional derivatives in the local rank chart -/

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

def diff (d : Data X) (A : Data X → Block u v) (x : Data X) : Block u v :=
  Matrix.of fun i j => fderiv ℝ (fun y => A y i j) x d

theorem Regular.near (h : Regular A b) : ∀ᶠ y in 𝓝 b, Regular A y :=
  eventually_all.mpr fun i => eventually_all.mpr fun j => (h i j).eventually_analyticAt

theorem Regular.dif (h : Regular A b) (d : Data X) : Regular (diff d A) b := by
  intro i j
  exact ((ContinuousLinearMap.apply ℝ ℝ d).analyticAt _).comp (h i j).fderiv

theorem Regular.entry (h : Regular A b) (d : Data X) (i j) :
    HasDerivAt (fun t : ℝ => A (b+t • d) i j) (diff d A b i j) 0 := by
  have hd : HasDerivAt (fun t : ℝ => b+t • d) d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add b
  exact (h i j).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)

theorem diff_congr {B : Data X → Block u v} (d : Data X) (h : A =ᶠ[𝓝 b] B) :
    diff d A =ᶠ[𝓝 b] diff d B := by
  filter_upwards [eventually_eventually_nhds.mpr h] with x hx
  ext i j
  have he : (fun z => A z i j) =ᶠ[𝓝 x] fun z => B z i j :=
    hx.mono fun _ e => congrArg (fun M : Block u v => M i j) e
  simp only [diff,Matrix.of_apply,he.fderiv_eq]

theorem diff_add {B : Data X → Block u v} (d : Data X) (h : Regular A b) (g : Regular B b) :
    diff d (fun y => A y + B y) =ᶠ[𝓝 b] fun y => diff d A y + diff d B y := by
  filter_upwards [h.near,g.near] with x hx hy
  ext i j
  exact ((hx.add hy).entry d i j).unique ((hx.entry d i j).add (hy.entry d i j))

theorem diff_mul {B : Data X → Block v c} (d : Data X) (h : Regular A b) (g : Regular B b) :
    diff d (fun y => A y * B y) =ᶠ[𝓝 b] fun y => diff d A y * B y + A y * diff d B y := by
  filter_upwards [h.near,g.near] with x hx hy
  ext i j
  have hh := (hx.mul hy).entry d i j
  simp only [Matrix.add_apply,Matrix.mul_apply,← Finset.sum_add_distrib] at hh ⊢
  apply hh.unique
  apply HasDerivAt.fun_sum
  intro k _
  simpa using! (hx.entry d i k).mul (hy.entry d k j)

def iter (A : Data X → Block u v) : List (Data X) → Data X → Block u v
  | [] => A
  | d::l => iter (diff d A) l

theorem iter_congr {B : Data X → Block u v} (l : List (Data X)) (h : A =ᶠ[𝓝 b] B) :
    iter A l b = iter B l b := by
  induction l generalizing A B with
  | nil => exact h.eq_of_nhds
  | cons d l ih => exact ih (diff_congr d h)

theorem iter_add {B : Data X → Block u v} (l : List (Data X)) (h : Regular A b) (g : Regular B b) :
    iter (fun y => A y+B y) l b = iter A l b + iter B l b := by
  induction l generalizing A B with
  | nil => rfl
  | cons d l ih => exact (iter_congr l (diff_add d h g)).trans (ih (h.dif d) (g.dif d))

def leibniz (A : Data X → Block u v) (B : Data X → Block v c)
    (b : Data X) : List (Data X) → Block u c
  | [] => A b * B b
  | d::l => leibniz (diff d A) B b l + leibniz A (diff d B) b l

theorem iter_mul {B : Data X → Block v c} (l : List (Data X)) (h : Regular A b) (g : Regular B b) :
    iter (fun y => A y*B y) l b = leibniz A B b l := by
  induction l generalizing A B with
  | nil => rfl
  | cons d l ih =>
    rw [iter,iter_congr l (diff_mul d h g),iter_add l ((h.dif d).mul g) (h.mul (g.dif d)),
      ih (h.dif d) g,ih h (g.dif d)]
    rfl

end Flatten

end MatrixComplexity.TensorAttention
