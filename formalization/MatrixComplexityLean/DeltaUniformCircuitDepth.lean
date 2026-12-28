import MatrixComplexityLean.DeltaRankProductProgram
import MatrixComplexityLean.DeltaExponentMonotonicity
import MatrixComplexityLean.DeltaPaddedTriangularCircuit

/-!
# Depth bounds independent of the rank base

An approximating rank decomposition may use a large base. The depth of
one reduction level grows logarithmically with that base, which cancels
the base dependence in the number of reduction levels.
-/

namespace MatrixComplexity.DeltaRule

private theorem binaryClog_le_succ_log (n : ℕ) : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
  Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : (1 : ℕ) < 2) n).le

theorem level_mul_binaryClog_le {s u : ℕ} (hs : 1 < s) (hu : 0 < u) :
    (Nat.log s u + 1) * Nat.clog 2 s ≤ 2 * Nat.clog 2 u + Nat.clog 2 s := by
  have h₂ : (1 : ℕ) < 2 := by decide
  have hslog : 1 ≤ Nat.log 2 s :=
    Nat.le_log_of_pow_le h₂ (by simpa only [pow_one] using (show 2 ≤ s from hs))
  have hclog : Nat.clog 2 s ≤ 2 * Nat.log 2 s := by
    have h := binaryClog_le_succ_log s
    omega
  have hlog : Nat.log 2 s * Nat.log s u ≤ Nat.log 2 u := by
    apply Nat.le_log_of_pow_le h₂
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (zero_lt_one.trans hs).ne') _).trans
      (Nat.pow_log_le_self s hu.ne')
  calc
    _ = Nat.log s u * Nat.clog 2 s + Nat.clog 2 s := by ring
    _ ≤ Nat.log s u * (2 * Nat.log 2 s) + Nat.clog 2 s :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hclog) _
    _ = 2 * (Nat.log 2 s * Nat.log s u) + Nat.clog 2 s := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hlog.trans (Nat.log_le_clog 2 u))) _

private theorem binaryClog_pow_le (s e : ℕ) : Nat.clog 2 (s ^ e) ≤ Nat.clog 2 s * e := by
  apply Nat.clog_le_of_le_pow
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : (1 : ℕ) < 2) s) e

theorem rankStepDepth_le_of_cardinalities (I J K T : Type*)
    [Fintype I] [Fintype J] [Fintype K] [Fintype T] {s w r : ℕ} (hs : 1 < s)
    (hI : Fintype.card I ≤ s ^ w) (hJ : Fintype.card J ≤ s ^ w)
    (hK : Fintype.card K ≤ s ^ w) (hT : Fintype.card T ≤ s ^ r) :
    RankProductProgram.stepDepth I J K T ≤ (2 * w + r + 2) * Nat.clog 2 s := by
  let L := Nat.clog 2 s
  have hL : 1 ≤ L := Nat.clog_pos (by decide : (1 : ℕ) < 2) hs
  have hPairs {x y : ℕ} (hx : x ≤ s ^ w) (hy : y ≤ s ^ w) :
      Nat.clog 2 (x * y) ≤ L * (w + w) :=
    (Nat.clog_mono_right 2 ((Nat.mul_le_mul hx hy).trans_eq (pow_add s w w).symm)).trans
      (binaryClog_pow_le s (w + w))
  have hInputs : RankBlockCircuit.inputDepth I J K ≤ 1 + L * (w + w) := by
    unfold RankBlockCircuit.inputDepth
    rw [Fintype.card_prod, Fintype.card_prod]
    exact max_le (Nat.add_le_add_left (hPairs hI hJ) 1) (Nat.add_le_add_left (hPairs hJ hK) 1)
  have hRank : Nat.clog 2 (Fintype.card T) ≤ L * r :=
    (Nat.clog_mono_right 2 hT).trans (binaryClog_pow_le s r)
  unfold RankProductProgram.stepDepth
  calc
    _ ≤ (1 + L * (w + w)) + 1 + L * r :=
      Nat.add_le_add (Nat.add_le_add_right hInputs 1) hRank
    _ = 2 + L * (w + w + r) := by ring
    _ ≤ 2 * L + L * (w + w + r) := Nat.add_le_add_right (by omega) _
    _ = (2 * w + r + 2) * Nat.clog 2 s := by unfold L; ring

theorem rankPaddingDepth_le (I J K T : Type*) [Fintype I] [Fintype J] [Fintype K]
    [Fintype T] {s u w r : ℕ} (hs : 1 < s) (hu : 0 < u)
    (hI : Fintype.card I ≤ s ^ w) (hJ : Fintype.card J ≤ s ^ w)
    (hK : Fintype.card K ≤ s ^ w) (hT : Fintype.card T ≤ s ^ r) :
    1 + (Nat.log s u + 1) * RankProductProgram.stepDepth I J K T ≤
      1 + (2 * w + r + 2) * (2 * Nat.clog 2 u + Nat.clog 2 s) := by
  calc
    _ ≤ 1 + (Nat.log s u + 1) * ((2 * w + r + 2) * Nat.clog 2 s) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (rankStepDepth_le_of_cardinalities I J K T hs hI hJ hK hT)) 1
    _ = 1 + (2 * w + r + 2) * ((Nat.log s u + 1) * Nat.clog 2 s) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (level_mul_binaryClog_le hs hu)) 1

theorem ceil_rpow_le_nat_pow {n e : ℕ} {a : ℝ} (hn : 1 ≤ n) (ha : a ≤ e) :
    ⌈(n : ℝ) ^ a⌉₊ ≤ n ^ e := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ha

theorem rankBase_le_nat_pow {s r w : ℕ} {a ε : ℝ} (hs : 1 ≤ s) (ha : 0 ≤ a)
    (hw : a ≤ w) (hε : ε ≤ 1)
    (hr : (r : ℝ) ≤ (s : ℝ) ^ (rectangularRankExponent a + ε)) : r ≤ s ^ (w + 3) := by
  have hExp : rectangularRankExponent a ≤ 2 + a := by
    unfold rectangularRankExponent
    exact csInf_le ⟨0, fun _ h => rectangularRankAdmissible_nonneg h⟩ (rectangularRankAdmissible_entrywise ha)
  have hBound : rectangularRankExponent a + ε ≤ ((w + 3 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hCast : (r : ℝ) ≤ ((s ^ (w + 3) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact hr.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs) hBound)
  exact Nat.cast_le.mp hCast

theorem rankPaddingDepth_le_for_capped_width (I J K T : Type*)
    [Fintype I] [Fintype J] [Fintype K] [Fintype T] {s N w r : ℕ} {c : ℝ}
    (hs : 1 < s) (hfit : s ≤ ⌈(N : ℝ) ^ c⌉₊) (hN : 1 ≤ N) (hc : c ≤ 2)
    (hI : Fintype.card I ≤ s ^ w) (hJ : Fintype.card J ≤ s ^ w)
    (hK : Fintype.card K ≤ s ^ w) (hT : Fintype.card T ≤ s ^ r) :
    1 + (Nat.log s ⌈(N : ℝ) ^ c⌉₊ + 1) * RankProductProgram.stepDepth I J K T ≤
      1 + (2 * w + r + 2) * (6 * Nat.clog 2 N) := by
  let u := ⌈(N : ℝ) ^ c⌉₊
  have hu : 0 < u := (zero_lt_one.trans hs).trans_le hfit
  have hClog : Nat.clog 2 s ≤ Nat.clog 2 u := Nat.clog_mono_right 2 hfit
  have hWidth : u ≤ N ^ 2 :=
    ceil_rpow_le_nat_pow (e := 2) hN (by simpa only [Nat.cast_ofNat] using hc)
  have hU : Nat.clog 2 u ≤ Nat.clog 2 N * 2 :=
    (Nat.clog_mono_right 2 hWidth).trans (binaryClog_pow_le N 2)
  exact (rankPaddingDepth_le I J K T hs hu hI hJ hK hT).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) 1)

theorem squareRankPaddingDepth_le {s r k : ℕ} (hs : 1 < s) (hr : r ≤ s ^ 4) :
    1 + (Nat.log s (2 ^ k) + 1) *
        RankProductProgram.stepDepth (Fin s) (Fin s) (Fin s) (Fin r) ≤
      17 * (k + Nat.clog 2 s + 1) := by
  have h₂ : (1 : ℕ) < 2 := by decide
  have hU : 0 < (2 : ℕ) ^ k := pow_pos (by decide : (0 : ℕ) < 2) _
  have hS : Fintype.card (Fin s) ≤ s ^ 1 := by simp
  have hR : Fintype.card (Fin r) ≤ s ^ 4 := by simpa only [Fintype.card_fin] using hr
  have h := rankPaddingDepth_le (Fin s) (Fin s) (Fin s) (Fin r) hs hU hS hS hS hR
  simp only [Nat.clog_pow 2 k h₂] at h
  exact h.trans (by omega)

theorem paddedInverse_depthBound_le_shifted (multiply : PowerTwoMultiplicationProvider)
    (D t : ℕ) (hmul : ∀ k, (multiply k).toMatrixProgram.depthBound ≤ D * (k + t + 1)) (n : ℕ) :
    (paddedUnitLowerInverseCircuit multiply n).toMatrixProgram.depthBound ≤
      (2 * D + 1) * (Nat.clog 2 n * (Nat.clog 2 n + t)) := by
  rw [paddedUnitLowerInverseCircuit_depthBound]
  have hDepth (k : ℕ) : (powerTwoInverseProgram multiply k).toMatrixProgram.depthBound ≤
      (2 * D + 1) * (k * (k + t)) := by
    induction k with
    | zero => simp [powerTwoInverseProgram_depth_zero]
    | succ k ih =>
      change (powerTwoInverseProgram multiply (k + 1)).toMatrixProgram.depthBound ≤ _
      rw [powerTwoInverseProgram_depth_succ]
      have hstep : (multiply k).toMatrixProgram.depthBound +
          (multiply k).toMatrixProgram.depthBound + 1 ≤ (2 * D + 1) * (k + t + 1) := by
        calc
          _ ≤ D * (k + t + 1) + D * (k + t + 1) + (k + t + 1) :=
            Nat.add_le_add (Nat.add_le_add (hmul k) (hmul k)) (by omega)
          _ = _ := by ring
      have hsum : k * (k + t) + (k + t + 1) ≤ (k + 1) * (k + 1 + t) := by
        calc
          _ ≤ k * (k + t) + (k + t + 1) + k := Nat.le_add_right _ _
          _ = _ := by ring
      calc
        _ ≤ (2 * D + 1) * (k * (k + t)) + (2 * D + 1) * (k + t + 1) := by omega
        _ = (2 * D + 1) * (k * (k + t) + (k + t + 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hsum
  exact hDepth _

theorem paddedInverse_depthBound_le_of_squareBase (multiply : PowerTwoMultiplicationProvider)
    {s n N : ℕ} (hs : s ≤ N) (hn : n ≤ N)
    (hmul : ∀ k,
      (multiply k).toMatrixProgram.depthBound ≤ 17 * (k + Nat.clog 2 s + 1)) :
    (paddedUnitLowerInverseCircuit multiply n).toMatrixProgram.depthBound ≤
      70 * (Nat.clog 2 N * Nat.clog 2 N) := by
  have hS := Nat.clog_mono_right 2 hs
  have hN := Nat.clog_mono_right 2 hn
  refine (paddedInverse_depthBound_le_shifted multiply 17 (Nat.clog 2 s) hmul n).trans ?_
  calc
    _ ≤ (2 * 17 + 1) * (Nat.clog 2 N * (Nat.clog 2 N + Nat.clog 2 N)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hN (Nat.add_le_add hN hS))
    _ = _ := by ring

private theorem binaryClog_le_realLog {N : ℕ} (hN : 2 ≤ N) :
    (Nat.clog 2 N : ℝ) ≤ (2 / Real.log 2) * Real.log (N : ℝ) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : 0 < N := by omega
  have hPositive : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hFloor : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (pow_pos (by norm_num) _)
    exact_mod_cast Nat.pow_log_le_self 2 hNpos.ne'
  have hCeil : (Nat.clog 2 N : ℝ) ≤ (Nat.log 2 N : ℝ) + 1 := by
    exact_mod_cast binaryClog_le_succ_log N
  have hOne : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    apply (le_div_iff₀ hPositive).mpr
    simpa only [one_mul] using Real.log_le_log (by norm_num) hN'
  calc
    _ ≤ (Nat.log 2 N : ℝ) + 1 := hCeil
    _ ≤ Real.log (N : ℝ) / Real.log 2 + Real.log (N : ℝ) / Real.log 2 :=
      add_le_add ((le_div_iff₀ hPositive).mpr hFloor) hOne
    _ = _ := by ring

/-- A nominal preparation and application budget measured in binary levels
gives one common real depth coefficient for the entire schedule. -/
theorem depthCoefficients_of_binary_levels (K B : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {N L J : ℕ}, 2 ≤ N →
      L ≤ K * Nat.clog 2 N → J ≤ B * (Nat.clog 2 N * Nat.clog 2 N) →
      ((2 * L + 1 + J : ℕ) : ℝ) ≤ D * Real.log (N : ℝ) ^ 2 ∧
      ((5 * L + 4 : ℕ) : ℝ) ≤ D * Real.log (N : ℝ) := by
  let C := 2 / Real.log 2
  have hC : 0 < C := div_pos (by norm_num) (Real.log_pos (by norm_num))
  let D₁ := ((2 * K + 1 + B : ℕ) : ℝ) * C ^ 2
  let D₂ := ((5 * K + 4 : ℕ) : ℝ) * C
  have hD₁ : 0 ≤ D₁ := by positivity
  have hD₂ : 0 ≤ D₂ := by positivity
  refine ⟨D₁ + D₂ + 1, by linarith, ?_⟩
  intro N L J hN hL hJ
  let t := Nat.clog 2 N
  have ht : 1 ≤ t := Nat.clog_pos (by decide : (1 : ℕ) < 2) hN
  have htt : t ≤ t * t := by simpa only [one_mul] using Nat.mul_le_mul_right t ht
  have hL' : L ≤ K * (t * t) := hL.trans (Nat.mul_le_mul_left K htt)
  have hUnit : 1 ≤ t * t := ht.trans htt
  have hPre : 2 * L + 1 + J ≤ (2 * K + 1 + B) * (t * t) := by
    calc
      _ ≤ 2 * (K * (t * t)) + 1 * (t * t) + B * (t * t) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hL') (by simpa using hUnit)) hJ
      _ = _ := by ring
  have hPost : 5 * L + 4 ≤ (5 * K + 4) * t := by
    calc
      _ ≤ 5 * (K * t) + 4 * t := Nat.add_le_add (Nat.mul_le_mul_left 5 hL)
        (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 4 ht)
      _ = _ := by ring
  have hLog : (t : ℝ) ≤ C * Real.log (N : ℝ) := binaryClog_le_realLog hN
  have hLogNonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  constructor
  · calc
      _ ≤ ((2 * K + 1 + B : ℕ) : ℝ) * (t : ℝ) ^ 2 := by
        rw [pow_two, ← Nat.cast_mul, ← Nat.cast_mul]
        exact_mod_cast hPre
      _ ≤ ((2 * K + 1 + B : ℕ) : ℝ) * (C * Real.log (N : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hLog _) (Nat.cast_nonneg _)
      _ = D₁ * Real.log (N : ℝ) ^ 2 := by dsimp [D₁]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · calc
      _ ≤ ((5 * K + 4 : ℕ) : ℝ) * (t : ℝ) := by exact_mod_cast hPost
      _ ≤ ((5 * K + 4 : ℕ) : ℝ) * (C * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg _)
      _ = D₂ * Real.log (N : ℝ) := by dsimp [D₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hLogNonneg

end MatrixComplexity.DeltaRule
