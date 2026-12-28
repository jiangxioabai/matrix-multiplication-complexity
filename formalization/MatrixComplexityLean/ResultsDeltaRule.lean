import MatrixComplexityLean.DeltaBatchSumLower
import MatrixComplexityLean.DeltaDepthCases
import MatrixComplexityLean.DeltaArbitraryChunks

/-!
# Batched Delta-rule readouts

Exact on all real inputs for the upper bound, fixed gate and fixed
positive key norm for the lower bound. Only the numerical specialization
uses the formula in equation (2).
-/
noncomputable section
namespace MatrixComplexity.DeltaRule
open Filter AsymptoticCosts MatrixProductVerification.AnalyticRank
open scoped Topology

variable {b β η : ℝ} {m : ℕ → ℕ}

/-- Theorem 3.1(ii) and Corollary 5.5. The size cutoff is independent
of the circuit to which the bound is applied. -/
theorem any_depth_delta_bound (hb : 0 < b) (hb₁ : b ≤ 1)
    (hη : 0 < η) (hα : β * η ^ 2 ≠ 0) (hdecay : β * η ^ 2 ≠ 1)
    (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hm : PowerGrowth (fun N => (m N:ℝ)) b) :
    ∀ ε > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ C : ArithmeticDeltaCircuit N N (m N),
      ComputesFinBDROn β η C.program C.output →
      (N:ℝ)^(deltaExponent b - ε) ≤ (C.program.arithmeticCount:ℝ) := by
  let S (N : ℕ) : Set ℕ := {w | ∃ C : ArithmeticDeltaCircuit N N (m N),
    ComputesFinBDROn β η C.program C.output ∧ C.program.arithmeticCount = w}
  let W (N : ℕ) := sInf (S N)
  have he : ∀ᶠ N : ℕ in atTop, (S N).Nonempty := by
    obtain ⟨_,_,_,_,h⟩ := divisionFree_delta_growth m hb hb₁ hbudget hm.lower hm.upper
    exact h.mono fun _ ⟨C,hc,_⟩ => ⟨_,C,fun x _ => hc.2 x,rfl⟩
  have hl : LowerBound (fun N => (W N:ℝ)) (deltaExponent b) := by
    unfold deltaExponent
    rw [← poweredOuterRankExponent_eq_longFirst hb]
    refine lowerBound_of_finiteRestrictionRanks m _ hb hbudget hm.lower hm.upper ?_
    intro a ha hba
    filter_upwards [eventually_validRestrictionSizes m hb hbudget hm.lower, hbudget,
      eventually_innerExponent_fits m ha hba hbudget hm.upper,he] with N hdim hN hfit hs
    obtain ⟨C,hc,hw⟩ := (csInf_mem hs : W N ∈ S N)
    obtain ⟨hc',hr,ht,_⟩ := restrictionSizes_fit hN
    have h := finBDR_full_batch_gate_lowerBound β η hη.le C.program C.output hc hα
      (sub_ne_zero.mpr hdecay.symm) hdim.2.2 hdim.1 ht hr.le hc' ha hfit
    have hw' : C.program.nonlinearCount ≤ C.program.arithmeticCount := by
      suffices ∀ {X : Type} {n : ℕ} (P : Program X n), P.nonlinearCount ≤ P.arithmeticCount from
        this C.program
      intro X n P
      induction P with
      | empty => rfl
      | push p g ih =>
        cases g <;> simp only [Program.arithmeticCount, Program.nonlinearCount,
          Gate.arithmeticCost, Gate.nonlinearCost] <;> omega
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Nat.cast_nonneg _)).trans
      (h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hw'.trans_eq hw)) (by norm_num)))
  intro ε hε
  filter_upwards [hl ε hε] with N hN
  intro C hc
  have hw : W N ≤ C.program.arithmeticCount :=
    csInf_le (OrderBot.bddBelow (S N)) ⟨C,hc,rfl⟩
  exact hN.trans (Nat.cast_le.mpr hw)

/-- A joint formulation of the work optimum and its depth-constrained
attainment. Both errors tend to zero, with no power-precision premise
on the width beyond the paper's hypothesis. -/
theorem delta_work_and_depth (hb : 0 < b) (hb₁ : b ≤ 1)
    (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hm : PowerGrowth (fun N => (m N:ℝ)) b) :
    PowerGrowth (fun N => (minimumDeltaWork N N (m N):ℝ)) (deltaExponent b) ∧
    ∃ D > (0 : ℝ), ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, ∃ C : ArithmeticDeltaCircuit N N (m N),
        C.Computes ∧ C.program.DivisionFree ∧
        (C.program.depth : ℝ) ≤ D * (Real.log (N : ℝ) ^ 2 +
          ((N : ℝ) / (m N : ℝ)) * Real.log (N : ℝ)) ∧
        (C.program.arithmeticCount : ℝ) = (N : ℝ) ^ (deltaExponent b + e N) :=
  ⟨PowerGrowth.iff_error.mpr (minimumDeltaWork_growth m hb hb₁ hbudget hm.lower hm.upper),
    divisionFree_delta_growth m hb hb₁ hbudget hm.lower hm.upper⟩

/-- The restriction of (2) to the weights actually used in this paper. -/
def DeltaNumericalFormula : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 →
    sInf {τ | LongFirstRankBigO t τ} =
      1 + t + (max 0 ((1+t)*t-t))^2 / (4*t*t)

theorem delta_exponent_value (formula : DeltaNumericalFormula) (hb : 0 < b) (hb₁ : b ≤ 1) :
    deltaExponent b = 2 + b^2/4 := by
  unfold deltaExponent
  rw [formula b hb hb₁,show (1+b)*b-b = b^2 by ring,max_eq_right (sq_nonneg b)]
  field_simp
  ring

theorem delta_numerical_growth (formula : DeltaNumericalFormula)
    (hb : 0 < b) (hb₁ : b ≤ 1) (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hm : PowerGrowth (fun N => (m N:ℝ)) b) :
    PowerGrowth (fun N => (minimumDeltaWork N N (m N):ℝ)) (2 + b^2/4) := by
  rw [← delta_exponent_value formula hb hb₁]
  exact (delta_work_and_depth hb hb₁ hbudget hm).1

theorem depth_exponent_cases {θ : ℝ} (hb : 0 < b) (hb' : b < 1)
    (hθ : 0 < θ) (_ht : θ < 1) :
    (1-b ≤ θ → deltaExponent (max b (1-θ)) = deltaExponent b) ∧
    (θ < 1-b → deltaExponent (max b (1-θ)) =
      θ + sInf {τ | LongFirstRankBigO (1-θ) τ}) ∧
    (DeltaNumericalFormula → deltaExponent (max b (1-θ)) = 2 + (max b (1-θ))^2/4) := by
  refine ⟨fun h => by rw [max_eq_left (by linarith : 1-θ ≤ b)],?_,?_⟩
  · intro h
    rw [max_eq_right (by linarith : b ≤ 1-θ)]
    unfold deltaExponent
    rw [sub_sub_cancel]
  · exact fun f => delta_exponent_value f (hb.trans_le (le_max_left _ _))
      (max_le hb'.le (by linarith))

end MatrixComplexity.DeltaRule
