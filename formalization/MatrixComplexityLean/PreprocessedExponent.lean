import MatrixComplexityLean.PreprocessedCosts
import MatrixComplexityLean.SoftmaxAsymptotics

/-!
# The batch exponent

The rank with the reference column deleted dominates the power bound
at N-1. This avoids any need for additivity of rank under direct sums.
-/

noncomputable section

namespace MatrixComplexity.PreprocessedAttention

open Set CircuitWork AsymptoticCosts MatrixProductVerification
  Tame Functional MeasureTheory DeltaRule Filter

variable {a β ε : ℝ} {b n d : ℕ}

theorem cache_work_upper (b : ℕ) (k : Keys n d) (v : Fin (n+1) → ℝ) :
    cacheCost b k v ≤ rectWork b (d+1) (n+1) + 5*b*(n+1) := by
  have hm : productCost b (d+1) n ≤ rectWork b (d+1) (n+1) := by
    apply csInf_le (s := {s | DF (matrixMap (Fin b) (Fin (d+1)) (Fin n)) s}) (OrderBot.bddBelow _)
    exact (rectWork_spec _ _ _).get (by simp) (by simp) (by simp)
  exact (cache_upper b k v).trans (by nlinarith)

theorem batch_upper_growth (ha : 0 ≤ a) (hb : 0 ≤ β) :
    Admissible (fun N => weightedWork β a 1 N + 5*(side β N:ℝ)*N) (rankOmega β a 1) := by
  have hp := ((side_growth hb).mul PowerGrowth.nat).upper.weaken (omega_pairs hb ha zero_le_one).2.2
  have h := (weighted_work_upper hb ha zero_le_one).add (hp.scale (show (0:ℝ) < 5 by norm_num))
  simpa only [mul_assoc] using h

/-- Corollary 2.5. N = n+1. The universal upper bound is separate
from the exceptional set in the lower bound. The proof works for all
nonnegative weights, including the paper's parameter ranges. -/
theorem batch_exponent (wilkie : Wilkie)
    (ha : 0 ≤ a) (hb : 0 ≤ β) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ n d : ℕ, n+1 = N → d+1 = side a N →
      (∀ (k : Keys n d) v, (cacheCost (side β N) k v:ℝ) ≤ (N:ℝ)^(rankOmega β a 1+ε)) ∧
      ∃ Z : Set (Keys n d), volume Z = 0 ∧ ∀ k ∉ Z, ∀ v : Fin (n+1) → ℝ, (∃ i j, v i ≠ v j) →
        (N:ℝ)^(rankOmega β a 1-ε) ≤ (cacheCost (side β N) k v:ℝ) := by
  filter_upwards [eventually_le_rpow_of_admissible (batch_upper_growth ha hb) he,
    batch_lower_growth ha hb ε he] with N hu hl
  intro n d hn hd
  constructor
  · intro k v
    have hh := (Nat.cast_le (α:=ℝ)).mpr (cache_work_upper (side β N) k v)
    rw [hn,hd] at hh
    unfold weightedWork at hu
    rw [side_unit] at hu
    exact hh.trans (by push_cast; exact hu)
  · obtain ⟨Z,hz,hh⟩ := uniform_local_lower wilkie n d
    refine ⟨Z,hz,?_⟩
    intro k hk v hv
    have hw := hh k hk (side β N) v hv univ isOpen_univ univ_nonempty _ (cache_spec _ _ _)
    rw [hd] at hw
    rw [show N-1 = n by omega] at hl
    apply hl.trans
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
    exact_mod_cast hw

end MatrixComplexity.PreprocessedAttention
