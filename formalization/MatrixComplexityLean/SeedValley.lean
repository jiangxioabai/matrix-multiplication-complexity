import MatrixComplexityLean.SeedCrossing

/-! # A family vanishing on the vertical disk, with a strict horizontal minimum -/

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

def left (y : I⊕J → K) (i : I) := y (.inl i)
def right (y : I⊕J → K) (j : J) := y (.inr j)

theorem lr (y : I⊕J → K) : Sum.elim (left y) (right y) = y := by
  funext i; cases i <;> rfl

theorem pair (x y : I⊕J → K) :
    dp x y = dp (left x) (left y) + dp (right x) (right y) := by
  simpa only [lr] using dp_split (left x) (left y) (right x) (right y)

def tilt (w : I → K) (y : I⊕J → K) := dp w (left y) + halfSquare (right y)
def push (w : I → K) (y : I⊕J → K) := Sum.elim w (right y)

theorem push_pair (w : I → K) (x y : I⊕J → K) :
    dp (push w x) y = dp w (left y) + dp (right x) (right y) := pair _ _

structure Valley (I J : Type) [Fintype I] [Fintype J] (R : ℝ) where
  cost : (I⊕J → ℝ) → ℝ
  force : (I⊕J → ℝ) → I⊕J → ℝ
  analytic : ∀ z ∈ disk (I⊕J) R, AnalyticAt ℝ cost z
  derivative : ∀ z ∈ disk (I⊕J) R, ∀ v, HasDerivAt (fun t : ℝ => cost (z+t • v))
    (dp (force z) v) 0
  flat : ∀ y ∈ disk J R, cost (vert I y) = 0
  minimum : ∀ x ∈ disk I R, 0 ≤ cost (hori J x)
  unique : ∀ x ∈ disk I R, cost (hori J x) = 0 → x = 0
  expr : Expr realOps (fun r : Sample ℝ (I⊕J) => cost r.2)
  expr_grad : ExprVec realOps (fun r : Sample ℝ (I⊕J) => force r.2)

variable {V : Valley I J R} {w : I → ℝ} {u : I ⊕ J → ℝ}

theorem tilt_analytic (w : I → ℝ) (z : I⊕J → ℝ) : AnalyticAt ℝ (tilt w) z := by
  change AnalyticAt ℝ (fun x : I⊕J → ℝ => (∑ i, w i * x (.inl i)) +
    (∑ j, x (.inr j)*x (.inr j))/2) z
  refine AnalyticAt.fun_add ?_ ?_
  · exact Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.fun_mul (analytic_proj (.inl i) z)
  · exact (Finset.analyticAt_fun_sum _ (fun j _ =>
      (analytic_proj (.inr j) z).fun_mul (analytic_proj (.inr j) z))).fun_div
        analyticAt_const two_ne_zero

def energy (V : Valley I J R) (w : I → ℝ) (t : ℝ) (z : I⊕J → ℝ) :=
  V.cost z - t*tilt w z

def residual (V : Valley I J R) (w : I → ℝ) (t : ℝ) (z : I⊕J → ℝ) :=
  V.force z - t • push w z

theorem energy_analytic (V : Valley I J R) (w : I → ℝ) (t : ℝ) {z} (h : z ∈ disk (I⊕J) R) :
    AnalyticAt ℝ (energy V w t) z :=
  (V.analytic z h).fun_sub (analyticAt_const.fun_mul (tilt_analytic w _))

theorem line (x v : I → ℝ) (i : I) :
    HasDerivAt (fun s : ℝ => (x+s • v) i) (v i) 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (x i)

theorem tilt_line (w : I → ℝ) (x a : I⊕J → ℝ) :
    HasDerivAt (fun s : ℝ => tilt w (x+s • a)) (dp (push w x) a) 0 := by
  have hr : DVec (fun s : ℝ => right (x+s • a)) (right a) 0 :=
    fun j => line x a (.inr j)
  have he := hr.squared
  rw [zero_smul,add_zero] at he
  rw [push_pair]
  exact (HasDerivAt.fun_sum (A:=fun i s => w i * left (x+s • a) i)
    (fun i _ => (line x a (.inl i)).const_mul (w i))).add he

theorem energy_grad (V : Valley I J R) (w : I → ℝ) (t : ℝ) (hu : u ∈ disk (I⊕J) R) :
    grad (energy V w t) u = residual V w t u := by
  apply ext_dp
  intro a
  have h := (V.derivative _ hu a).sub ((tilt_line w u a).const_mul t)
  have hl : HasDerivAt (fun s : ℝ => u+s • a) a 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add u
  have hg := ((energy_analytic V w t (by simpa using hu :
      u+(0:ℝ) • a ∈ disk (I⊕J) R)).hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt 0 hl)
  rw [grad_pair,residual,dp_sub,dp_scale]
  simpa only [zero_smul,add_zero] using hg.unique h

end Link

end MatrixComplexity.LimitedRandomness
