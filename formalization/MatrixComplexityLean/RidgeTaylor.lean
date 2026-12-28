import MatrixComplexityLean.RidgeSystems
import MatrixComplexityLean.AnalyticTaylorHom

/-! # Directional Taylor coefficients of the ridge equations -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

open Matrix AnalyticTaylor PowerSeries

namespace Taylor

variable {n d s k : ℕ}


def tc (k : ℕ) (f : ℝ → ℝ) : ℝ := coeff k (series 0 f)

theorem tc_dot [Fintype I] (k : ℕ) (a b : Data I) (u : ℝ → Data I)
    (hu : ∀ i, AnalyticAt ℝ (fun t => u t i) 0) :
    tc (k+1) (fun t => (fun i => a i + t * b i) ⬝ᵥ u t) =
      a ⬝ᵥ (fun i => tc (k+1) (fun t => u t i)) + b ⬝ᵥ (fun i => tc k (fun t => u t i)) := by
  classical
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  generalize (Finset.univ : Finset I) = S
  induction S using Finset.induction with
  | empty => simp [tc]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have h (j : I) : AnalyticAt ℝ (fun t => (a j + t * b j) * u t j) 0 :=
      (analyticAt_const.fun_add ((show AnalyticAt ℝ (fun t : ℝ => t) 0 from analyticAt_id).fun_mul analyticAt_const)).fun_mul (hu j)
    unfold tc at *
    rw [series_add (h i) (Finset.analyticAt_fun_sum S (fun j _ => h j)),map_add,ih]
    congr 1
    rw [series_mul (f:=fun t => a i + t*b i)
      (analyticAt_const.fun_add ((show AnalyticAt ℝ (fun t : ℝ => t) 0 from analyticAt_id).fun_mul analyticAt_const)) (hu i),
      series_add analyticAt_const ((show AnalyticAt ℝ (fun t : ℝ => t) 0 from analyticAt_id).fun_mul analyticAt_const),
      series_mul (f:=fun t => t) analyticAt_id analyticAt_const,series_id,series_const,
      series_const,add_mul,mul_assoc,map_add,coeff_succ_X_mul,coeff_C_mul,coeff_C_mul]

def path (x z : Data (PredictionIn n d)) (t : ℝ) : Data (PredictionIn n d) :=
  fun i => x i + t * z i

def w (x z : Data (PredictionIn n d)) (t : ℝ) := weights (train (path x z t))
def r (x z : Data (PredictionIn n d)) (t : ℝ) :=
  rhs (train (path x z t)) - left (train (path x z t)) *ᵥ w x z t

def W (x : Data (PredictionIn n d)) (k : ℕ) (z : Data (PredictionIn n d)) (i : Fin d) :=
  tc k (fun t => w x z t i)
def R (x : Data (PredictionIn n d)) (k : ℕ) (z : Data (PredictionIn n d)) (i : Fin n) :=
  tc k (fun t => r x z t i)
def F (x : Data (PredictionIn n d)) (k : ℕ) (z : Data (PredictionIn n d)) :=
  tc k (fun t => prediction (path x z t) ())
def Y (k : ℕ) (z : Data (PredictionIn n d)) := if k = 0 then rhs (train z) else 0
def U (x : Data (PredictionIn n d)) (k : ℕ) (z : Data (PredictionIn n d)) :=
  Y k z - left (train z) *ᵥ W x k z

variable (x z : Data (PredictionIn n d))

theorem w_an (i : Fin d) : AnalyticAt ℝ (fun t => w x z t i) 0 := by
  obtain ⟨P,_,_,hp⟩ := weights_work n d
  have ha : AnalyticAt ℝ (fun t => train (path x z t)) 0 :=
    analyticAt_pi_iff.mpr fun j => analyticAt_const.fun_add ((show AnalyticAt ℝ (fun t : ℝ => t) 0 from analyticAt_id).fun_mul analyticAt_const)
  have h : (fun t => w x z t i) = fun t => P.value (train (path x z t)) i := by
    funext t; rw [(hp _ trivial).2]; rfl
  rw [h]
  exact (P.program.analyticAt_eval _ (hp _ trivial).1 (P.port i)).comp ha

theorem r_an (i : Fin n) : AnalyticAt ℝ (fun t => r x z t i) 0 := by
  have h : AnalyticAt ℝ (fun t => rhs (train (path x z t)) i) 0 :=
    analyticAt_const.fun_add ((show AnalyticAt ℝ (fun t : ℝ => t) 0 from analyticAt_id).fun_mul analyticAt_const)
  exact h.fun_sub (Finset.analyticAt_fun_sum Finset.univ fun j _ =>
    (analyticAt_const.fun_add ((show AnalyticAt ℝ (fun t : ℝ => t) 0 from analyticAt_id).fun_mul analyticAt_const)).fun_mul (w_an x z j))

theorem w_eq (t : ℝ) : w x z t = (left (train (path x z t)))ᵀ *ᵥ r x z t := by
  let a := train (path x z t)
  have hw : gram (left a) *ᵥ weights a = (left a)ᵀ *ᵥ rhs a := by
    rw [weights,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (gram_unit _),Matrix.one_mulVec]
  rw [gram,Matrix.add_mulVec,Matrix.one_mulVec] at hw
  change weights a = (left a)ᵀ *ᵥ (rhs a - left a *ᵥ weights a)
  rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,← hw,add_sub_cancel_right]

theorem tc_linear (k : ℕ) (a b : ℝ) :
    tc (k+1) (fun t => a + t*b) = if k = 0 then b else 0 := by
  rw [tc,series_add analyticAt_const ((show AnalyticAt ℝ (fun t : ℝ => t) 0 from analyticAt_id).fun_mul analyticAt_const),
    series_mul (f:=fun t => t) analyticAt_id analyticAt_const,series_id,series_const,series_const,
    map_add,coeff_C,if_neg (Nat.succ_ne_zero _),zero_add,coeff_succ_X_mul,coeff_C]

theorem r_step (k : ℕ) :
    R x (k+1) z = U x k z - left (train x) *ᵥ W x (k+1) z := by
  funext i
  have hl : AnalyticAt ℝ (fun t => rhs (train (path x z t)) i) 0 :=
    analyticAt_const.fun_add ((show AnalyticAt ℝ (fun t : ℝ => t) 0 from analyticAt_id).fun_mul analyticAt_const)
  have hr : AnalyticAt ℝ (fun t => (left (train (path x z t)) *ᵥ w x z t) i) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun j _ =>
      (analyticAt_const.fun_add ((show AnalyticAt ℝ (fun t : ℝ => t) 0 from analyticAt_id).fun_mul analyticAt_const)).fun_mul (w_an x z j)
  have hy : tc (k+1) (fun t => rhs (train (path x z t)) i) = Y (n:=n) k z i := by
    dsimp [Y]; rw [ite_apply]; exact tc_linear k (rhs (train x) i) (rhs (train z) i)
  have hm : tc (k+1) (fun t => (left (train (path x z t)) *ᵥ w x z t) i) =
      (left (train x) *ᵥ W x (k+1) z) i + (left (train z) *ᵥ W x k z) i :=
    tc_dot k (left (train x) i) (left (train z) i) (w x z) (w_an x z)
  unfold R r
  simp only [Pi.sub_apply]
  unfold tc at hy hm ⊢
  rw [series_sub hl hr,map_sub,hy,hm,U,Pi.sub_apply]
  ring

theorem w_step (k : ℕ) :
    W x (k+1) z = (gram (left (train x)))⁻¹ *ᵥ
      ((left (train x))ᵀ *ᵥ U x k z + (left (train z))ᵀ *ᵥ R x k z) := by
  have h : W x (k+1) z = (left (train x))ᵀ *ᵥ R x (k+1) z + (left (train z))ᵀ *ᵥ R x k z := by
    funext j
    unfold W
    simp_rw [w_eq x z]
    exact tc_dot k ((left (train x))ᵀ j) ((left (train z))ᵀ j) (r x z) (r_an x z)
  rw [r_step,Matrix.mulVec_sub,Matrix.mulVec_mulVec] at h
  have hg : gram (left (train x)) *ᵥ W x (k+1) z =
      (left (train x))ᵀ *ᵥ U x k z + (left (train z))ᵀ *ᵥ R x k z := by
    rw [gram,Matrix.add_mulVec,Matrix.one_mulVec]
    exact (congrArg (· + ((left (train x))ᵀ * left (train x)) *ᵥ W x (k+1) z) h).trans (by abel)
  rw [← hg,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (gram_unit _),Matrix.one_mulVec]

theorem f_step (k : ℕ) :
    F x (k+1) z = ask x ⬝ᵥ W x (k+1) z + ask z ⬝ᵥ W x k z :=
  tc_dot k (ask x) (ask z) (w x z) (w_an x z)

end Taylor

end MatrixComplexity.RidgePrediction
