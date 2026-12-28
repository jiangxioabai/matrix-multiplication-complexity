import MatrixComplexityLean.PreprocessedScoreLinearSystem
import MatrixComplexityLean.PreprocessedWronskian
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Nonsingularity of the fixed-value score-recovery system

The derivative matrix has a nonsingular tail at some point of every
query interval. The determinant may vanish at some query points.
-/

namespace MatrixComplexity.PreprocessedAttention

open Matrix Set
open scoped ContDiff

noncomputable section

variable {m : ℕ}

def lineScoreWeight (frequency amplitude : Fin (m + 1) → ℝ) (t : ℝ) (j : Fin (m + 1)) :=
  amplitude j * Real.exp (frequency j * t)

def lineScoreReadout (frequency amplitude values : Fin (m + 1) → ℝ) (t : ℝ) : ℝ :=
  (∑ j, values j * lineScoreWeight frequency amplitude t j) /
    (∑ j, lineScoreWeight frequency amplitude t j)

def scoreDerivativeMatrix (frequency amplitude values : Fin (m + 1) → ℝ) (t : ℝ) :
    Matrix (Fin m) (Fin (m + 1)) ℝ :=
  fun r j => derivativeCoefficient (lineScoreReadout frequency amplitude values) (values j) (frequency j) r.val t

private theorem lineScoreWeight_pos (frequency amplitude : Fin (m + 1) → ℝ)
    (ha : ∀ j, 0 < amplitude j) (j : Fin (m + 1)) (t : ℝ) : 0 < lineScoreWeight frequency amplitude t j :=
  mul_pos (ha j) (Real.exp_pos _)

private theorem lineScoreWeight_analytic (frequency amplitude : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) (t : ℝ) : AnalyticAt ℝ (fun u => lineScoreWeight frequency amplitude u j) t := by
  have hexp : AnalyticAt ℝ Real.exp (frequency j * t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.exp_analytic _
  exact analyticAt_const.mul (hexp.comp (analyticAt_const.mul analyticAt_id))

private theorem lineScoreDenominator_pos (frequency amplitude : Fin (m + 1) → ℝ)
    (ha : ∀ j, 0 < amplitude j) (t : ℝ) : 0 < ∑ j, lineScoreWeight frequency amplitude t j :=
  (lineScoreWeight_pos frequency amplitude ha 0 t).trans_le
    (Finset.single_le_sum (fun j _ => (lineScoreWeight_pos frequency amplitude ha j t).le) (Finset.mem_univ 0))

theorem lineScoreReadout_analytic (frequency amplitude values : Fin (m + 1) → ℝ)
    (ha : ∀ j, 0 < amplitude j) (t : ℝ) : AnalyticAt ℝ (lineScoreReadout frequency amplitude values) t := by
  have hw (j : Fin (m + 1)) := lineScoreWeight_analytic frequency amplitude j t
  have hnum : AnalyticAt ℝ (fun u => ∑ j, values j * lineScoreWeight frequency amplitude u j) t :=
    Finset.analyticAt_fun_sum _ (fun j _ => analyticAt_const.mul (hw j))
  have hden : AnalyticAt ℝ (fun u => ∑ j, lineScoreWeight frequency amplitude u j) t :=
    Finset.analyticAt_fun_sum _ (fun j _ => hw j)
  exact hnum.div hden (lineScoreDenominator_pos frequency amplitude ha t).ne'

private theorem lineCentered_analytic (frequency amplitude values : Fin (m + 1) → ℝ)
    (ha : ∀ j, 0 < amplitude j) (j : Fin (m + 1)) (t : ℝ) :
    AnalyticAt ℝ (fun u => centeredWeight values (lineScoreWeight frequency amplitude u) j) t :=
  (analyticAt_const.sub (lineScoreReadout_analytic frequency amplitude values ha t)).mul
    (lineScoreWeight_analytic frequency amplitude j t)

theorem scoreDerivativeMatrix_mulVec_zero (frequency amplitude values : Fin (m + 1) → ℝ)
    (ha : ∀ j, 0 < amplitude j) (t : ℝ) :
    (scoreDerivativeMatrix frequency amplitude values t).mulVec (lineScoreWeight frequency amplitude t) = 0 := by
  let g (j : Fin (m + 1)) (u : ℝ) := centeredWeight values (lineScoreWeight frequency amplitude u) j
  have hgSum : (fun u : ℝ => ∑ j, g j u) = 0 := by
    funext u
    dsimp only [g, centeredWeight, Pi.zero_apply]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      div_mul_cancel₀ _ (lineScoreDenominator_pos frequency amplitude ha u).ne', sub_self]
  funext r
  have hg (j : Fin (m + 1)) : ContDiffAt ℝ r.val (g j) t :=
    (lineCentered_analytic frequency amplitude values ha j t).contDiffAt
  have hF : ContDiffAt ℝ r.val (lineScoreReadout frequency amplitude values) t :=
    (lineScoreReadout_analytic frequency amplitude values ha t).contDiffAt
  have hd (j : Fin (m + 1)) := iteratedDeriv_centered_exponential
    (lineScoreReadout frequency amplitude values) (values j) (amplitude j) (frequency j) r.val t hF
  have h := congrArg (fun h : ℝ → ℝ => iteratedDeriv r.val h t) hgSum
  change iteratedDeriv r.val (fun u => ∑ j, g j u) t = iteratedDeriv r.val (0 : ℝ → ℝ) t at h
  rw [iteratedDeriv_fun_sum (fun j _ => hg j), iteratedDeriv_const_zero] at h
  change (∑ j, scoreDerivativeMatrix frequency amplitude values t r j * lineScoreWeight frequency amplitude t j) = 0
  exact (Finset.sum_congr rfl (fun j _ => (hd j).symm)).trans h

theorem exists_nonsingular_scoreDerivativeTail (frequency amplitude values : Fin (m + 1) → ℝ)
    {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) (ha : ∀ j, 0 < amplitude j)
    (hv : ∃ i j, values i ≠ values j)
    (hpairs : Set.InjOn (fun p : Fin (m + 1) × Fin (m + 1) => frequency p.1 + frequency p.2)
      (↑(increasingKeyPairs (Fin (m + 1))) : Set (Fin (m + 1) × Fin (m + 1)))) :
    ∃ t ∈ U, ((scoreDerivativeMatrix frequency amplitude values t).submatrix id Fin.succ).det ≠ 0 := by
  let g (j : Fin m) (u : ℝ) := centeredWeight values (lineScoreWeight frequency amplitude u) j.succ
  have hind : LocallyIndependent g U := by
    intro V _ hV hVne c hvanish
    exact centered_exponential_tail_coefficients_eq_zero frequency amplitude values c hV hVne ha hv hpairs hvanish
  obtain ⟨t, ht, hdet⟩ := exists_finWronskian_det_ne_zero g U hU hne
    (fun j u _ => lineCentered_analytic frequency amplitude values ha j.succ u) hind
  let M := (scoreDerivativeMatrix frequency amplitude values t).submatrix id Fin.succ
  let D := Matrix.diagonal fun j : Fin m => lineScoreWeight frequency amplitude t j.succ
  have hfactor : finWronskian g t = M * D := by
    ext r j
    rw [show D = Matrix.diagonal _ from rfl, Matrix.mul_diagonal]
    have hF : ContDiffAt ℝ r.val (lineScoreReadout frequency amplitude values) t :=
      (lineScoreReadout_analytic frequency amplitude values ha t).contDiffAt
    exact iteratedDeriv_centered_exponential (lineScoreReadout frequency amplitude values)
      (values j.succ) (amplitude j.succ) (frequency j.succ) r.val t hF
  rw [hfactor, Matrix.det_mul] at hdet
  exact ⟨t, ht, fun hz => hdet (by rw [show M.det = 0 from hz, zero_mul])⟩

end

end MatrixComplexity.PreprocessedAttention
