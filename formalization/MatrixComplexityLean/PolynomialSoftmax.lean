import MatrixComplexityLean.SoftmaxAsymptotics
import MatrixComplexityLean.SoftmaxProjectionRank
import MatrixComplexityLean.PolynomialAttentionEvaluation
import MatrixComplexityLean.PrecisionModel
import MatrixComplexityLean.TrafficProjection

/-!
# Global one-channel softmax exponent

This proves the comparison result cited on page 5 of the polynomial
attention paper. The rational trace projection holds on the whole
input space, so its mixed tensor can be evaluated at the origin.
-/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention

open AsymptoticCosts DeltaRule CircuitWork Filter Set
  MatrixProductVerification.ReverseCompiler PreprocessedAttention Functional

def softmax (N d : ℕ) (z : Data (Inputs N d)) (i : Fin N) :=
  readout N d Real.exp z i / ∑ j, Real.exp (score z i j)

def softmaxCost (a : ℝ) (N : ℕ) := (minimumEAC (softmax N (width a N)):ℝ)
def softmaxGamma (a : ℝ) := logExponent (softmaxCost a)

/-- Exact Softmax Attention Has the Rectangular Matrix-Multiplication
Exponent in Extended Arithmetic Circuits, Corollary 2. Only the global
one-channel assertion cited by the paper is required here. -/
def SoftmaxCorollaryTwo : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1 → PowerGrowth (softmaxCost a) (rankOmega 1 a 1)

theorem softmax_lower {n d s : ℕ} (h : EAC univ (softmax (n+1) d) s) :
    rectRank (n+1) d n ≤ 2*s := by
  obtain ⟨c,hc,_,hv⟩ := h
  obtain ⟨P,hP⟩ := exists_source_of_standardRegularAt c.program 0 (hv 0 trivial).1
  have hr : ∀ z ∈ (univ : Set (Data (Inputs (n+1) d))), P.toProgram.StandardRegularAt z := by
    rw [hP]
    exact fun z hz => (hv z hz).1
  have he (i) : ∀ z ∈ (univ : Set (Data (Inputs (n+1) d))),
      P.toProgram.eval z (c.port i) = AttentionPrecision.att z i := by
    rw [hP]
    exact fun z hz => congrFun (hv z hz).2 i
  choose a ha using fun o : Fin (n+1) × Fin n => Communication.exp_log_span
    isOpen_univ isPreconnected_univ (mem_univ 0) P hr o.1 _ (he o.1) o.2.succ 0
  have hw : P.toProgram.arithmeticCount ≤ s := by rw [hP]; exact hc
  apply le_trans _ (Nat.mul_le_mul_left 2 hw)
  apply projected_differences_rank P (hr 0 trivial) (fun o j => (a o j:ℝ))
  intro o z
  have hh := ha o z trivial
  have hz (p q : Fin (n+1)) : score (0 : Data (Inputs (n+1) d)) p q = 0 := by simp [score]
  simpa only [Communication.delta,hz,sub_zero,sourceTrace,id_eq] using hh

theorem softmax_corollary : SoftmaxCorollaryTwo := by
  intro a ha _
  constructor
  · apply AttentionPrecision.high_upper (W:=fun n => minimumEAC (softmax n (width a n))) ha.le
    filter_upwards [eventually_gt_atTop 0] with n hn
    letI : NeZero n := ⟨hn.ne'⟩
    exact minimumEAC_le (AttentionPrecision.exact_work n (width a n))
  · intro ε hε
    filter_upwards [batch_lower_growth ha.le zero_le_one ε hε, eventually_gt_atTop 0] with n h hn
    rw [side_unit] at h
    apply h.trans
    cases n with
    | zero => omega
    | succ n =>
      let d := width a (n+1)
      have hm : EAC univ (softmax (n+1) d) (minimumEAC (softmax (n+1) d)) :=
        csInf_mem (s:={s | EAC univ (softmax (n+1) d) s})
          ⟨_,AttentionPrecision.exact_work (n+1) d⟩
      rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
      unfold softmaxCost
      exact_mod_cast softmax_lower hm

end MatrixComplexity.ExactPolynomialAttention
