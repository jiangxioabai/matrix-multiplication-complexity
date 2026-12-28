import MatrixComplexityLean.RectangularRankPowerProgram
import MatrixComplexityLean.RectangularRankBase
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Asymptotic bounds for the rectangular arithmetic program

The work bound absorbs the linear factor in the recursion level into
arbitrarily small exponent slack. The depth bound converts the same level
to a logarithm of the matrix dimension.
-/

noncomputable section

namespace MatrixComplexity.DeltaRule.RectangularRankPowerProgram

open Filter MatrixProductVerification.AnalyticRank

variable {s p rank : ℕ}

/-- A fixed exact base decomposition becomes a uniform work bound. -/
theorem code_work_eventually_le (D : Decomposition s p rank) (hs : 1 < s) {a τ ε : ℝ}
    (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ (p : ℝ)) (hsp : s * p ≤ rank) (hss : s * s ≤ rank)
    (hτ : 0 ≤ τ) (hRank : (rank : ℝ) ≤ (s : ℝ) ^ τ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ((code D hs ha hp N).arithmeticCount : ℝ) ≤ C * (N : ℝ) ^ (τ + ε) := by
  let q := (s : ℝ) ^ ε
  let S := s * p + p * s + s * s
  let C := (1 + 3 * (S : ℝ)) * (rank : ℝ) * q ^ 2
  have hs' : (1 : ℝ) < s := by exact_mod_cast hs
  have hspos : (0 : ℝ) < s := zero_lt_one.trans hs'
  have hr : 0 < rank := (Nat.mul_pos (by omega : 0 < s) (by omega : 0 < s)).trans_le hss
  have hrpos : (0 : ℝ) < rank := Nat.cast_pos.mpr hr
  have hq : 1 < q := Real.one_lt_rpow hs' hε
  have hqpos : 0 < q := zero_lt_one.trans hq
  have hCoefficient : 0 < 1 + 3 * (S : ℝ) := by positivity
  have hC : 0 < C := mul_pos (mul_pos hCoefficient hrpos) (pow_pos hqpos 2)
  have hpoly : ∀ᶠ k : ℕ in atTop, (k : ℝ) ≤ q ^ k := by
    have hlittle := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 1 hq
    filter_upwards [hlittle.bound (show (0 : ℝ) < 1 from zero_lt_one)] with k hk
    simpa only [pow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),
      abs_of_nonneg (pow_nonneg hqpos.le k)] using hk
  have hlogt : Tendsto (fun N => Nat.log s N + 2) atTop atTop := by
    refine tendsto_atTop.mpr (fun K => (eventually_ge_atTop (s ^ K)).mono (fun N hN => ?_))
    exact (Nat.le_log_of_pow_le hs hN).trans (Nat.le_add_right _ _)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hlogt.eventually hpoly, eventually_ge_atTop (1 : ℕ)] with N hpolyN hN
  let k := Nat.log s N
  have hkle : (s : ℝ) ^ k ≤ (N : ℝ) := by
    exact_mod_cast (Nat.pow_log_le_self s (Nat.ne_of_gt hN))
  have hpoly' : (k : ℝ) + 2 ≤ q ^ (k + 2) := by
    simpa only [k, Nat.cast_add, Nat.cast_ofNat] using hpolyN
  have hlinear : 1 + 3 * ((k : ℝ) + 1) * (S : ℝ) ≤ (1 + 3 * (S : ℝ)) * q ^ (k + 2) := by
    calc
      _ ≤ (1 + 3 * (S : ℝ)) * ((k : ℝ) + 2) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) S]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpoly' hCoefficient.le
  have hRankPower : (rank : ℝ) ^ k ≤ ((s : ℝ) ^ k) ^ τ :=
    (pow_le_pow_left₀ hrpos.le hRank k).trans_eq (Real.rpow_pow_comm hspos.le τ k)
  have hqPower : q ^ k = ((s : ℝ) ^ k) ^ ε := Real.rpow_pow_comm hspos.le ε k
  have hWork : (code D hs ha hp N).arithmeticCount ≤ (1 + 3 * (k + 1) * S) * rank ^ (k + 1) :=
    code_arithmeticCount_le_rank_power D hs ha hp hsp hss N
  calc
    ((code D hs ha hp N).arithmeticCount : ℝ) ≤
        (1 + 3 * ((k : ℝ) + 1) * (S : ℝ)) * (rank : ℝ) ^ (k + 1) := by exact_mod_cast hWork
    _ ≤ ((1 + 3 * (S : ℝ)) * q ^ (k + 2)) * (rank : ℝ) ^ (k + 1) :=
      mul_le_mul_of_nonneg_right hlinear (pow_nonneg hrpos.le _)
    _ = C * ((rank : ℝ) ^ k * q ^ k) := by
      dsimp only [C]
      rw [pow_add q k 2, pow_succ (rank : ℝ) k]
      ring
    _ ≤ C * (((s : ℝ) ^ k) ^ τ * ((s : ℝ) ^ k) ^ ε) := by
      rw [← hqPower]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRankPower (pow_nonneg hqpos.le _)) hC.le
    _ = C * (((s : ℝ) ^ k) ^ (τ + ε)) := by rw [Real.rpow_add (pow_pos hspos _) τ ε]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (pow_nonneg hspos.le _) hkle (add_nonneg hτ hε.le)) hC.le

/-- The compiled circuit has logarithmic dependency depth for every `N ≥ 2`. -/
theorem code_depth_log_le (D : Decomposition s p rank) (hs : 1 < s) {a : ℝ}
    (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ (p : ℝ)) : ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 2 ≤ N → ((code D hs ha hp N).program.depth : ℝ) ≤ C * Real.log (N : ℝ) := by
  let L : ℝ := RankProductProgram.stepDepth (Fin s) (Fin p) (Fin s) (Fin rank)
  let A := (1 + L) / Real.log 2
  let B := L / Real.log (s : ℝ)
  have hs' : (1 : ℝ) < s := by exact_mod_cast hs
  have hspos : (0 : ℝ) < s := zero_lt_one.trans hs'
  have hLogs : 0 < Real.log (s : ℝ) := Real.log_pos hs'
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hA : 0 < A := div_pos (by linarith) hLog2
  have hB : 0 ≤ B := div_nonneg hL hLogs.le
  refine ⟨A + B, add_pos_of_pos_of_nonneg hA hB, ?_⟩
  intro N hN
  let k := Nat.log s N
  have hKle : (s : ℝ) ^ k ≤ (N : ℝ) := by
    exact_mod_cast (Nat.pow_log_le_self s (by omega : N ≠ 0))
  have hKlog : (k : ℝ) ≤ Real.log (N : ℝ) / Real.log (s : ℝ) := by
    apply (le_div_iff₀ hLogs).mpr
    rw [← Real.log_pow (s : ℝ) k]
    exact Real.log_le_log (pow_pos hspos _) hKle
  have hLogN : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hOffset : 1 + L ≤ A * Real.log (N : ℝ) := by
    calc
      _ = A * Real.log 2 := (div_mul_cancel₀ _ hLog2.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hLogN hA.le
  have hDepth : (code D hs ha hp N).program.depth ≤
      1 + (k + 1) * RankProductProgram.stepDepth (Fin s) (Fin p) (Fin s) (Fin rank) :=
    code_depth_le D hs ha hp N
  calc
    ((code D hs ha hp N).program.depth : ℝ) ≤ 1 + ((k : ℝ) + 1) * L := by unfold L; exact_mod_cast hDepth
    _ ≤ 1 + (Real.log (N : ℝ) / Real.log (s : ℝ) + 1) * L :=
      add_le_add_right (mul_le_mul_of_nonneg_right (add_le_add_left hKlog 1) hL) 1
    _ = (1 + L) + B * Real.log (N : ℝ) := by dsimp only [B]; ring
    _ ≤ A * Real.log (N : ℝ) + B * Real.log (N : ℝ) := add_le_add_left hOffset _
    _ = _ := by ring

/-- Uniform genuine circuits for the rectangular shape, with the stated
power bound on work and logarithmic bound on depth. -/
def AsymptoticProgramBound (a τ : ℝ) : Prop :=
  ∃ Cw Cd : ℝ, 0 < Cw ∧ 0 < Cd ∧ ∀ᶠ N : ℕ in atTop,
    ∃ (n : ℕ) (P : Program (Input N ⌈(N : ℝ) ^ a⌉₊) n) (out : Output N → Fin n),
      P.DivisionFree ∧ (P.arithmeticCount : ℝ) ≤ Cw * (N : ℝ) ^ τ ∧
      (P.depth : ℝ) ≤ Cd * Real.log (N : ℝ) ∧
      ∀ input i j, P.eval input (out (i, j)) = (leftMatrix input * rightMatrix input) i j

theorem asymptoticPrograms_of_base (D : Decomposition s p rank) (hs : 1 < s) {a τ ε : ℝ}
    (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ (p : ℝ)) (hsp : s * p ≤ rank) (hss : s * s ≤ rank)
    (hτ : 0 ≤ τ) (hRank : (rank : ℝ) ≤ (s : ℝ) ^ τ) (hε : 0 < ε) :
    AsymptoticProgramBound a (τ + ε) := by
  obtain ⟨Cw, hw, hWork⟩ := code_work_eventually_le D hs ha hp hsp hss hτ hRank hε
  obtain ⟨Cd, hd, hDepth⟩ := code_depth_log_le D hs ha hp
  refine ⟨Cw, Cd, hw, hd, ?_⟩
  filter_upwards [hWork, eventually_ge_atTop (2 : ℕ)] with N hW hN
  let c := code D hs ha hp N
  exact ⟨c.length, c.program, c.port, code_divisionFree D hs ha hp N, hW, hDepth N hN,
    code_correct D hs ha hp N⟩

/-- For every positive slack, an exact base yields real division-free
rectangular multiplication circuits at the rectangular rank exponent
plus that slack, with logarithmic dependency depth. -/
theorem asymptoticPrograms_near_rectangularRankExponent {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    AsymptoticProgramBound a (rectangularRankExponent a + ε) := by
  let half := ε / 2
  have hhalf : 0 < half := by dsimp [half]; positivity
  obtain ⟨s, r, hs, ⟨D⟩, hRank⟩ := exists_rectangularRankBase ha hhalf
  let p := ⌈(s : ℝ) ^ a⌉₊
  have hspos : 0 < s := by omega
  have hp : (s : ℝ) ^ a ≤ (p : ℝ) := Nat.le_ceil _
  have hppos : 0 < p := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hspos) _)
  obtain ⟨hsp, hss⟩ := equalOuterPairSizes_le_rank hspos hppos D
  have hnonempty : {τ : ℝ | RectangularRankAdmissible a τ}.Nonempty :=
    ⟨2 + a, rectangularRankAdmissible_entrywise ha⟩
  have ωnonneg : 0 ≤ rectangularRankExponent a :=
    le_csInf hnonempty (fun τ hτ => rectangularRankAdmissible_nonneg hτ)
  have h := asymptoticPrograms_of_base D hs ha hp hsp hss (add_nonneg ωnonneg hhalf.le) hRank hhalf
  have hexp : rectangularRankExponent a + half + half = rectangularRankExponent a + ε := by
    dsimp [half]; ring
  exact hexp ▸ h

end MatrixComplexity.DeltaRule.RectangularRankPowerProgram
