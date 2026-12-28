import MatrixComplexityLean.VerificationGateRegularity

/-!
# Real analyticity of the regular arithmetic paths

At regular points, each register and the equality potential are real analytic.
This supplies the analytic functions to be restricted to compact boxes in a
local subanalytic proof about the tilted minimum.
-/

noncomputable section

namespace MatrixComplexity.MatrixProductVerification.AnalyticRank

variable {X : Type*}

/-- The real logarithm inherits analyticity from the local inverse of the exponential. -/
private theorem analyticAt_positiveLog {u : ℝ} (hu : 0 < u) :
    AnalyticAt ℝ Real.log u := by
  let e := Real.expPartialHomeomorph
  let i := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 u hu.ne')
  have htarget : u ∈ e.target := hu
  have hexp : AnalyticAt ℝ e (e.symm u) := analyticAt_rexp
  have hderiv : fderiv ℝ e (e.symm u) = (i : ℝ →L[ℝ] ℝ) := by
    change fderiv ℝ Real.exp (Real.log u) = _
    apply ContinuousLinearMap.ext
    intro z
    rw [fderiv_eq_smul_deriv, (Real.hasDerivAt_exp (Real.log u)).deriv, Real.exp_log hu]
    simp [i, smul_eq_mul]
  exact e.analyticAt_symm htarget hexp hderiv

/-- Each register of a regular standard arithmetic path is real analytic. -/
theorem Program.analyticAt_eval [Fintype X] {n : ℕ} (P : Program X n)
    (base : X → ℝ) (h : P.StandardRegularAt base) (g : Fin n) :
    AnalyticAt ℝ (fun value => P.eval value g) base := by
  induction P with
  | empty => exact Fin.elim0 g
  | push prev gate ih =>
    have hprev := ih h.1
    refine Fin.cases ?_ hprev g
    cases gate with
    | constant a => exact analyticAt_const
    | input x => exact (ContinuousLinearMap.proj (R := ℝ) x).analyticAt base
    | add a b => exact (hprev a).add (hprev b)
    | sub a b => exact (hprev a).sub (hprev b)
    | unary op a =>
      have hkind : op = Unary.exp ∨ (op = Unary.log ∧ 0 < prev.eval base a) := h.2
      rcases hkind with rfl | ⟨rfl, ha⟩
      · exact analyticAt_rexp.comp (hprev a)
      · exact (analyticAt_positiveLog ha).comp (f := fun value => prev.eval value a) (hprev a)
    | binary op a b =>
      have hkind : op = Binary.mul ∨ (op = Binary.div ∧ prev.eval base b ≠ 0) := h.2
      rcases hkind with rfl | ⟨rfl, hb⟩
      · exact (hprev a).mul (hprev b)
      · exact (hprev a).div (hprev b) hb

/-- The half-squared sum of residuals is analytic on the regular domain. -/
theorem Program.analyticAt_equalityPotential [Fintype X] {n : ℕ} (P : Program X n)
    (tests : List (Fin n × Fin n)) (base : X → ℝ) (h : P.StandardRegularAt base) :
    AnalyticAt ℝ (P.equalityPotential tests) base := by
  unfold Program.equalityPotential
  apply AnalyticAt.div_const
  induction tests with
  | nil => exact analyticAt_const
  | cons test tests ih =>
    simpa only [List.map_cons, List.sum_cons] using!
      (((P.analyticAt_eval base h test.1).sub (P.analyticAt_eval base h test.2)).pow 2).add ih

/-- A compact part of the regular domain is contained in the domain of
analyticity of the potential. -/
theorem Program.analyticOnNhd_equalityPotential [Fintype X] {n : ℕ} (P : Program X n)
    (tests : List (Fin n × Fin n)) :
    AnalyticOnNhd ℝ (P.equalityPotential tests) {base | P.StandardRegularAt base} :=
  fun base hbase => P.analyticAt_equalityPotential tests base hbase

end MatrixComplexity.MatrixProductVerification.AnalyticRank
