import MatrixComplexityLean.DeltaChunkRankProviders
import MatrixComplexityLean.DeltaCompiledUpperBound
import MatrixComplexityLean.DeltaInverseCircuitCosts
import MatrixComplexityLean.DeltaPowerTwoProvider
import MatrixComplexityLean.DeltaVariableWidth
import MatrixComplexityLean.RectangularRankProgramGrowth

/-!
# Uniform arithmetic providers for the Delta upper bound

The four rectangular products share one rank-power estimate and the square
inverse uses an independently chosen binary multiplication family. Rounded
padding fits the variable channel count inside a fixed power shape.
-/

noncomputable section

namespace MatrixComplexity.DeltaRule

open Filter MatrixComplexity.AsymptoticCosts RectangularRankPowerProgram
open scoped Topology

private def rankPowerWork (s p r k : ℕ) : ℕ :=
  (1 + 3 * k * (s * p + p * s + s * s)) * r ^ k

private def rankPowerStepDepth (s p r : ℕ) : ℕ :=
  max (RankProductProgram.stepDepth (Fin s) (Fin p) (Fin s) (Fin r))
    (max (RankProductProgram.stepDepth (Fin s) (Fin s) (Fin p) (Fin r))
      (RankProductProgram.stepDepth (Fin p) (Fin s) (Fin s) (Fin r)))

private theorem rankFamily_hasBounds {s p r k N m I J : ℕ}
    (base : Decomposition s p r) (multiply : PowerTwoMultiplicationProvider)
    (hm : m ≤ N) (hms : m ≤ s ^ k) (hNp : N ≤ p ^ k) (hsp : s * p ≤ r) (hss : s * s ≤ r)
    (hInv : ∀ n ≤ m, (paddedUnitLowerInverseCircuit multiply n).program.arithmeticCount ≤ I ∧
      (paddedUnitLowerInverseCircuit multiply n).depthBound ≤ J) :
    HasDeltaSubprogramBounds N m (rankPowerWork s p r k) I (1 + k * rankPowerStepDepth s p r) J := by
  let ops := chunkRankSubprogramFamily (N := N) base multiply (le_refl m) hm hms hNp
  let L := rankPowerStepDepth s p r
  have hps : p * s ≤ r := by simpa only [Nat.mul_comm p s] using hsp
  have hdepth₁ : RankProductProgram.stepDepth (Fin s) (Fin p) (Fin s) (Fin r) ≤ L := le_max_left _ _
  have hdepth₂ : RankProductProgram.stepDepth (Fin s) (Fin s) (Fin p) (Fin r) ≤ L :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hdepth₃ : RankProductProgram.stepDepth (Fin p) (Fin s) (Fin s) (Fin r) ≤ L :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨ops, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hn := scheduledChunk_intervalLength_le_width N m i.val
    have hns := hn.trans hms
    refine ⟨(ops i).gram.toMatrixProgram.work_le.trans ?_, ?_⟩
    · exact restrictThreeCircuit_workBound_le_rank_power base hns hNp hns hsp hps hss
    · exact Nat.add_le_add_left (Nat.mul_le_mul_left k hdepth₁) 1
  · intro i
    have hns := (scheduledChunk_intervalLength_le_width N m i.val).trans hms
    refine ⟨(ops i).stateProduct.toMatrixProgram.work_le.trans ?_, ?_⟩
    · exact restrictThreeCircuit_workBound_le_rank_power base hns hNp hms hsp hps hss
    · exact Nat.add_le_add_left (Nat.mul_le_mul_left k hdepth₁) 1
  · intro i
    have hns := (scheduledChunk_intervalLength_le_width N m i.val).trans hms
    refine ⟨(ops i).residualProduct.toMatrixProgram.work_le.trans ?_, ?_⟩
    · have h := restrictThreeCircuit_workBound_le_rank_power
        (rotateRectangularCoefficients (rotateRectangularCoefficients base)) hns hns (hm.trans hNp) hss hsp hsp
      have heq : s * s + s * p + s * p = s * p + p * s + s * s := by ring
      simpa only [rankPowerWork, heq] using! h
    · exact Nat.add_le_add_left (Nat.mul_le_mul_left k hdepth₂) 1
  · intro i
    have hns := (scheduledChunk_intervalLength_le_width N m i.val).trans hms
    refine ⟨(ops i).outgoingProduct.toMatrixProgram.work_le.trans ?_, ?_⟩
    · have h := restrictThreeCircuit_workBound_le_rank_power (rotateRectangularCoefficients base)
        hNp hns hms hps hss hps
      have heq : p * s + s * s + p * s = s * p + p * s + s * s := by ring
      simpa only [rankPowerWork, heq] using! h
    · exact Nat.add_le_add_left (Nat.mul_le_mul_left k hdepth₃) 1
  · intro i
    exact hInv _ (scheduledChunk_intervalLength_le_width N m i.val)

private theorem rankPowerWork_eventually_le {s p r : ℕ} (hs : 1 < s) (hss : s * s ≤ r)
    {τ η : ℝ} (hτ : 0 ≤ τ) (hRank : (r : ℝ) ≤ (s : ℝ) ^ τ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℕ in atTop,
      (rankPowerWork s p r (Nat.log s U + 1) : ℝ) ≤ C * (U : ℝ) ^ (τ + η) := by
  let q := (s : ℝ) ^ η
  let S : ℕ := s * p + p * s + s * s
  let C := (1 + 3 * (S : ℝ)) * (r : ℝ) * q ^ 2
  have hs₁ : (1 : ℝ) < s := by exact_mod_cast hs
  have hspos : (0 : ℝ) < s := zero_lt_one.trans hs₁
  have hsNat : 0 < s := zero_lt_one.trans hs
  have hrs : (0 : ℝ) < r := Nat.cast_pos.mpr ((Nat.mul_pos hsNat hsNat).trans_le hss)
  have hq : 1 < q := Real.one_lt_rpow hs₁ hη
  have hqpos : 0 < q := zero_lt_one.trans hq
  have hC : 0 < C := mul_pos (mul_pos (by positivity) hrs) (pow_pos hqpos _)
  have hpoly : ∀ᶠ k : ℕ in atTop, (k : ℝ) ≤ q ^ k := by
    have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 1 hq
    filter_upwards [h.bound (show (0 : ℝ) < 1 from zero_lt_one)] with k hk
    simpa only [pow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),
      abs_of_nonneg (pow_nonneg hqpos.le k)] using hk
  have hlogt : Tendsto (fun U : ℕ => Nat.log s U + 2) atTop atTop := by
    apply tendsto_atTop.2
    intro K
    exact (eventually_ge_atTop (s ^ K)).mono fun U hu =>
      (Nat.le_log_of_pow_le hs hu).trans (Nat.le_add_right _ _)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hlogt.eventually hpoly, eventually_ge_atTop (1 : ℕ)] with U hpolyU hU
  let k := Nat.log s U
  have hkle : (s : ℝ) ^ k ≤ (U : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self s (Nat.ne_of_gt hU)
  have hlinear : 1 + 3 * ((k : ℝ) + 1) * (S : ℝ) ≤ (1 + 3 * (S : ℝ)) * q ^ (k + 2) := by
    calc
      _ ≤ (1 + 3 * (S : ℝ)) * ((k : ℝ) + 2) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) S]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [k, Nat.cast_add, Nat.cast_ofNat] using hpolyU) (by positivity)
  have hrankPower : (r : ℝ) ^ k ≤ ((s : ℝ) ^ k) ^ τ :=
    (pow_le_pow_left₀ hrs.le hRank k).trans_eq (Real.rpow_pow_comm hspos.le τ k)
  have hqPower : q ^ k = ((s : ℝ) ^ k) ^ η := Real.rpow_pow_comm hspos.le η k
  calc
    (rankPowerWork s p r (Nat.log s U + 1) : ℝ) =
        (1 + 3 * ((k : ℝ) + 1) * (S : ℝ)) * (r : ℝ) ^ (k + 1) := by
      simp [rankPowerWork, k, S]
    _ ≤ (1 + 3 * (S : ℝ)) * q ^ (k + 2) * (r : ℝ) ^ (k + 1) :=
      mul_le_mul_of_nonneg_right hlinear (pow_nonneg hrs.le _)
    _ = C * ((r : ℝ) ^ k * q ^ k) := by
      dsimp [C]
      rw [pow_add q k 2, pow_succ (r : ℝ) k]
      ring
    _ ≤ C * (((s : ℝ) ^ k) ^ τ * ((s : ℝ) ^ k) ^ η) := by
      rw [← hqPower]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrankPower (pow_nonneg hqpos.le _)) hC.le
    _ = C * (((s : ℝ) ^ k) ^ (τ + η)) := by rw [Real.rpow_add (pow_pos hspos _) τ η]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (pow_nonneg hspos.le _) hkle (add_nonneg hτ hη.le)) hC.le

private theorem ceilPadded_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => ⌈(N : ℝ) ^ c⌉₊) atTop atTop := by
  have h : Tendsto (fun N : ℕ => (N : ℝ) ^ c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop
  exact tendsto_atTop.2 fun K => (tendsto_atTop.1 h (K : ℝ)).mono fun N hN =>
    Nat.cast_le.mp (hN.trans (Nat.le_ceil ((N : ℝ) ^ c)))

private theorem ceilPadded_le_twice {c : ℝ} (hc : 0 ≤ c) {N : ℕ} (hN : 1 ≤ N) :
    (⌈(N : ℝ) ^ c⌉₊ : ℝ) ≤ 2 * (N : ℝ) ^ c := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpow := Real.one_le_rpow hN' hc
  have hceil := (Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg N) c)).le
  linarith

private theorem padded_power_budget {c τ γ : ℝ} (hc : 0 ≤ c) (hτ : 0 ≤ τ) (hγ : c * τ ≤ γ)
    {N : ℕ} (hN : 1 ≤ N) :
    (⌈(N : ℝ) ^ c⌉₊ : ℝ) ^ τ ≤ (2 : ℝ) ^ τ * (N : ℝ) ^ γ := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc
    _ ≤ (2 * (N : ℝ) ^ c) ^ τ := Real.rpow_le_rpow (Nat.cast_nonneg _) (ceilPadded_le_twice hc hN) hτ
    _ = (2 : ℝ) ^ τ * (N : ℝ) ^ (c * τ) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) c), ← Real.rpow_mul (Nat.cast_nonneg N)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN' hγ) (by positivity)

private def baseBudget (b : ℝ) : ℕ := ⌈1 / b⌉₊ + 1
private def uniformLevel (b : ℝ) : ℕ := (2 * baseBudget b + (baseBudget b + 3) + 2) * 6 + 1

private theorem max_rotation_depth {s p r N : ℕ} {b c : ℝ} (hs : 1 < s)
    (hfit : s ≤ ⌈(N : ℝ) ^ c⌉₊) (hN : 2 ≤ N) (hc : c ≤ 2)
    (hp : p ≤ s ^ baseBudget b) (hr : r ≤ s ^ (baseBudget b + 3)) :
    1 + (Nat.log s ⌈(N : ℝ) ^ c⌉₊ + 1) * rankPowerStepDepth s p r ≤
      uniformLevel b * Nat.clog 2 N := by
  have h₁ : Fintype.card (Fin s) ≤ s ^ baseBudget b := by
    rw [Fintype.card_fin]
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by omega : 0 < s) (show 1 ≤ baseBudget b from Nat.succ_pos _))
  have h₂ : Fintype.card (Fin p) ≤ s ^ baseBudget b := by simpa using hp
  have h₃ : Fintype.card (Fin r) ≤ s ^ (baseBudget b + 3) := by simpa using hr
  have hlog : 1 ≤ Nat.clog 2 N := by
    have h := Nat.clog_mono_right 2 hN
    exact (show 1 ≤ Nat.clog 2 2 by decide).trans h
  have hn : 1 ≤ N := by omega
  have ha := rankPaddingDepth_le_for_capped_width _ _ _ _ hs hfit hn hc h₁ h₂ h₁ h₃
  have hb := rankPaddingDepth_le_for_capped_width _ _ _ _ hs hfit hn hc h₁ h₁ h₂ h₃
  have hd := rankPaddingDepth_le_for_capped_width _ _ _ _ hs hfit hn hc h₂ h₁ h₁ h₃
  unfold rankPowerStepDepth
  simp only [mul_max_of_nonneg _ _ (Nat.zero_le _),add_max]
  apply le_trans (max_le ha (max_le hb hd))
  unfold uniformLevel
  exact (Nat.add_le_add_right hlog _).trans_eq (by ring)

/-- Actual rank-power and triangular-inverse circuits supply the uniform
subprogram estimates of the compiled Delta upper bound. -/
private theorem deltaSubprogramBounds_with_depth (m : ℕ → ℕ) {b ε : ℝ}
    (hb : 0 < b) (hb₁ : b ≤ 1) (hε : 0 < ε)
    (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hwidth : Admissible (fun N => (m N : ℝ)) b) (he : ε ≤ 1)
    {B : ℝ} (hDepth : ∀ {N L J : ℕ}, 2 ≤ N →
      L ≤ uniformLevel b * Nat.clog 2 N → J ≤ 70 * (Nat.clog 2 N * Nat.clog 2 N) →
      ((2 * L + 1 + J : ℕ) : ℝ) ≤ B * Real.log (N : ℝ) ^ 2 ∧
      ((5 * L + 4 : ℕ) : ℝ) ≤ B * Real.log (N : ℝ)) :
    ∃ A > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ∃ R I L J : ℕ, HasDeltaSubprogramBounds N (m N) R I L J ∧
        (↑(7 * R + I) : ℝ) ≤ A * (N : ℝ) ^ (poweredOuterRankExponent b + ε / 2) ∧
        (↑(2 * L + 1 + J) : ℝ) ≤ B * Real.log (N : ℝ) ^ 2 ∧
        (↑(5 * L + 4) : ℝ) ≤ B * Real.log (N : ℝ) := by
  let ω := rectangularRankExponent (1 / b)
  have hω : 0 ≤ ω := (by norm_num : (0 : ℝ) ≤ 2).trans
    (two_le_rectangularRankExponent (one_div_pos.mpr hb).le)
  let δ := ε / (16 * (ω + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  let c := b + δ
  have hc : 0 < c := add_pos hb hδ
  have hbc : b ≤ c := le_add_of_nonneg_right hδ.le
  have hc_sub : c - b = δ := by dsimp [c]; ring
  let a := 1 / c
  have ha : 0 < a := one_div_pos.mpr hc
  have hca : c * a = 1 := mul_div_cancel₀ _ hc.ne'
  let η := ε / (16 * (c + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  have hδω : δ * ω ≤ ε / 16 := by
    calc
      δ * ω ≤ δ * (ω + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = ε / 16 := by dsimp [δ]; field_simp [show ω + 1 ≠ 0 by positivity] <;> ring
  have hcη : c * η ≤ ε / 16 := by
    calc
      c * η ≤ (c + 1) * η := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le
      _ = ε / 16 := by dsimp [η]; field_simp [show c + 1 ≠ 0 by positivity] <;> ring
  let τrect := rectangularRankExponent a + η
  let τsq := rectangularRankExponent 1 + η
  let γ := poweredOuterRankExponent b + ε / 2
  have hτrect : 0 ≤ τrect := add_nonneg
    ((by norm_num : (0 : ℝ) ≤ 2).trans (two_le_rectangularRankExponent ha.le)) hη.le
  have hτsq : 2 ≤ τsq := (two_le_rectangularRankExponent zero_le_one).trans (le_add_of_nonneg_right hη.le)
  have hγ : 0 ≤ γ := by
    dsimp [γ]
    linarith [one_add_le_poweredOuterRankExponent hb]
  have hωc := poweredOuterRankExponent_eq hc ⟨_, rectangularRankAdmissible_entrywise ha.le⟩
  have hωc' := poweredOuterRankExponent_expanded hb hbc
  rw [hωc, hc_sub] at hωc'
  have hrectPower : c * τrect ≤ γ := by
    calc
      _ = c * rectangularRankExponent a + c * η := by dsimp only [τrect]; ring
      _ ≤ poweredOuterRankExponent b + δ * ω + c * η := add_le_add hωc' le_rfl
      _ ≤ γ := by dsimp [γ]; linarith
  have hsqPower : c * τsq ≤ γ := by
    have h := squareExponent_scaled_le_expanded_budget (η := η) hb hb₁ hbc
    rw [hc_sub] at h
    exact h.trans (by dsimp [γ]; linarith)
  obtain ⟨s, r, hs, ⟨base⟩, hRank⟩ := exists_rectangularRankBase ha.le (half_pos hη)
  let p := ⌈(s : ℝ) ^ a⌉₊
  have hspos : 0 < s := zero_lt_one.trans hs
  have hppos : 0 < p := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hspos) a)
  have hp : (s : ℝ) ^ a ≤ (p : ℝ) := Nat.le_ceil _
  obtain ⟨hsp, hss⟩ := equalOuterPairSizes_le_rank hspos hppos base
  have hbaseExp : 0 ≤ rectangularRankExponent a + η / 2 :=
    add_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans (two_le_rectangularRankExponent ha.le)) (half_pos hη).le
  obtain ⟨Cr, hCr, hRankWork⟩ := rankPowerWork_eventually_le (p := p) hs hss hbaseExp hRank (half_pos hη)
  have hexp : rectangularRankExponent a + η / 2 + η / 2 = τrect := by dsimp [τrect]; ring
  rw [hexp] at hRankWork
  have hc2 : c ≤ 2 := by
    have hd : δ ≤ 1 := (div_le_iff₀ (by positivity : 0 < 16 * (ω + 1))).mpr (by linarith)
    exact add_le_add hb₁ hd |>.trans (by norm_num)
  have hη₁ : η ≤ 1 := (div_le_iff₀ (by positivity : 0 < 16 * (c + 1))).mpr (by linarith)
  have haCap : a ≤ (baseBudget b : ℝ) := by
    refine (one_div_le_one_div_of_le hb hbc).trans ?_
    unfold baseBudget
    push_cast
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  have hpCap : p ≤ s ^ baseBudget b := ceil_rpow_le_nat_pow hspos haCap
  have hrCap : r ≤ s ^ (baseBudget b + 3) :=
    rankBase_le_nat_pow hspos ha.le haCap (by linarith : η / 2 ≤ 1) hRank
  obtain ⟨multiply, Ainv, _, hAinv, _, hMulWork, _, hshift⟩ :=
    exists_powerTwoMultiplicationProvider_near_squareExponent hη
  obtain ⟨baseInv,hMulDepth⟩ := hshift hη₁
  let Kinv := (2 * Ainv + 1) * (2 : ℝ) ^ τsq
  let Cr' := Cr * (2 : ℝ) ^ τrect
  let Ci := Kinv * (2 : ℝ) ^ τsq
  have hKinv : 0 < Kinv := by positivity
  have hCr' : 0 < Cr' := by positivity
  have hCi : 0 < Ci := by positivity
  refine ⟨7 * Cr' + (Ci + 1), by positivity, ?_⟩
  let U (N : ℕ) : ℕ := ⌈(N : ℝ) ^ c⌉₊
  have hfit : ∀ᶠ N : ℕ in atTop, m N ≤ U N := by
    filter_upwards [eventually_le_rpow_of_admissible hwidth hδ] with N hN
    exact Nat.cast_le.mp (hN.trans (Nat.le_ceil _))
  have hRankPadded := (ceilPadded_tendsto hc).eventually hRankWork
  filter_upwards [hbudget, hfit, hRankPadded, eventually_ge_atTop (2 : ℕ),
      (ceilPadded_tendsto hc).eventually (eventually_ge_atTop s),eventually_ge_atTop baseInv]
    with N hm hmU hR hN hsU hiN
  let k := Nat.log s (U N) + 1
  let R := rankPowerWork s p r k
  let I := ⌈Kinv * (U N : ℝ) ^ τsq⌉₊
  let L := 1 + k * rankPowerStepDepth s p r
  let J := 70 * (Nat.clog 2 N * Nat.clog 2 N)
  have hN₁ : 1 ≤ N := by omega
  have hN₁' : (1 : ℝ) ≤ N := by exact_mod_cast hN₁
  obtain ⟨hUs, hUp⟩ := powerShape hs ha.le hp (U N)
  have hNUreal : (N : ℝ) ≤ (U N : ℝ) ^ a := by
    calc
      _ = ((N : ℝ) ^ c) ^ a := by rw [← Real.rpow_mul (Nat.cast_nonneg N), hca, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Nat.le_ceil _) ha.le
  have hNU : N ≤ ⌈(U N : ℝ) ^ a⌉₊ := Nat.cast_le.mp (hNUreal.trans (Nat.le_ceil _))
  have hInv (n : ℕ) (hnm : n ≤ m N) :
      (paddedUnitLowerInverseCircuit multiply n).program.arithmeticCount ≤ I ∧
        (paddedUnitLowerInverseCircuit multiply n).depthBound ≤ J := by
    constructor
    · apply (paddedUnitLowerInverseCircuit multiply n).toMatrixProgram.work_le.trans
      by_cases hn : 0 < n
      · have hnU : (n : ℝ) ≤ (U N : ℝ) := by exact_mod_cast hnm.trans hmU
        apply (Nat.cast_le (α := ℝ)).mp
        exact (paddedInverse_workBound_le multiply hAinv.le hτsq hMulWork n hn).trans
          ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n) hnU
            ((by norm_num : (0 : ℝ) ≤ 2).trans hτsq)) hKinv.le).trans (Nat.le_ceil _))
      · have hz : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hn)
        subst n
        change 0 ≤ I
        exact Nat.zero_le _
    · exact paddedInverse_depthBound_le_of_squareBase multiply hiN (hnm.trans hm) hMulDepth
  have hL : L ≤ uniformLevel b * Nat.clog 2 N :=
    max_rotation_depth hs hsU hN hc2 hpCap hrCap
  have hD := hDepth hN hL (le_refl J)
  refine ⟨R, I, L, J, rankFamily_hasBounds base multiply hm (hmU.trans hUs) (hNU.trans hUp) hsp hss hInv,
    ?_, hD.1, hD.2⟩
  have hR' : (R : ℝ) ≤ Cr' * (N : ℝ) ^ γ := by
    refine hR.trans ?_
    simpa only [Cr', mul_assoc] using
      mul_le_mul_of_nonneg_left (padded_power_budget hc.le hτrect hrectPower hN₁) hCr.le
  have hI : (I : ℝ) ≤ (Ci + 1) * (N : ℝ) ^ γ := by
    calc
      _ ≤ Kinv * (U N : ℝ) ^ τsq + 1 :=
        (Nat.ceil_lt_add_one (mul_nonneg hKinv.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))).le
      _ ≤ Kinv * ((2 : ℝ) ^ τsq * (N : ℝ) ^ γ) + (N : ℝ) ^ γ :=
        add_le_add (mul_le_mul_of_nonneg_left (padded_power_budget hc.le
          ((by norm_num : (0 : ℝ) ≤ 2).trans hτsq) hsqPower hN₁) hKinv.le) (Real.one_le_rpow hN₁' hγ)
      _ = _ := by dsimp only [Ci]; ring
  change ((7 * R + I : ℕ) : ℝ) ≤ (7 * Cr' + (Ci + 1)) * (N : ℝ) ^ γ
  push_cast
  calc
    _ ≤ 7 * (Cr' * (N : ℝ) ^ γ) + (Ci + 1) * (N : ℝ) ^ γ :=
      add_le_add (mul_le_mul_of_nonneg_left hR' (by norm_num)) hI
    _ = _ := by ring

/-- All exponent tolerances share one depth coefficient. A smaller
tolerance can increase the starting size and the work coefficient. -/
theorem uniform_deltaSubprogramBounds (m : ℕ → ℕ) {b : ℝ}
    (hb : 0 < b) (hb₁ : b ≤ 1)
    (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hwidth : Admissible (fun N => (m N : ℝ)) b) :
    ∃ B > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ A > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ∃ R I L J : ℕ, HasDeltaSubprogramBounds N (m N) R I L J ∧
        (↑(7 * R + I) : ℝ) ≤ A * (N : ℝ) ^ (poweredOuterRankExponent b + ε / 2) ∧
        (↑(2 * L + 1 + J) : ℝ) ≤ B * Real.log (N : ℝ) ^ 2 ∧
        (↑(5 * L + 4) : ℝ) ≤ B * Real.log (N : ℝ) := by
  obtain ⟨B,hB,hD⟩ := depthCoefficients_of_binary_levels (uniformLevel b) 70
  refine ⟨B,hB,?_⟩
  intro ε hε
  have he' : 0 < min ε 1 := lt_min hε zero_lt_one
  obtain ⟨A,hA,hu⟩ := deltaSubprogramBounds_with_depth m hb hb₁ he' hbudget hwidth
    (min_le_right _ _) hD
  refine ⟨A,hA,?_⟩
  filter_upwards [hu,eventually_ge_atTop (1:ℕ)] with N hu' hN
  obtain ⟨R,I,L,J,p,w,d,e⟩ := hu'
  refine ⟨R,I,L,J,p,w.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) ?_) hA.le),d,e⟩
  linarith [min_le_left ε (1:ℝ)]

theorem exists_deltaSubprogramBounds_for_variable_width (m : ℕ → ℕ) {b ε : ℝ}
    (hb : 0 < b) (hb₁ : b ≤ 1) (hε : 0 < ε)
    (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hwidth : Admissible (fun N => (m N : ℝ)) b) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ N : ℕ in atTop,
      ∃ R I L J : ℕ, HasDeltaSubprogramBounds N (m N) R I L J ∧
        (↑(7 * R + I) : ℝ) ≤ A * (N : ℝ) ^ (poweredOuterRankExponent b + ε / 2) ∧
        (↑(2 * L + 1 + J) : ℝ) ≤ B * Real.log (N : ℝ) ^ 2 ∧
        (↑(5 * L + 4) : ℝ) ≤ B * Real.log (N : ℝ) := by
  obtain ⟨B,hB,h⟩ := uniform_deltaSubprogramBounds m hb hb₁ hbudget hwidth
  obtain ⟨A,hA,hp⟩ := h ε hε
  exact ⟨A,B,hA,hB,hp⟩

/-- Division-free canonical Delta circuits attain the work exponent and the
two-phase depth bound for a variable number of value channels. -/
theorem exists_compiledDelta_at_exponent (m : ℕ → ℕ) {b ε : ℝ}
    (hb : 0 < b) (hb₁ : b ≤ 1) (hε : 0 < ε)
    (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hmLower : LowerBound (fun N => (m N : ℝ)) b)
    (hmUpper : Admissible (fun N => (m N : ℝ)) b) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      ∃ C : ArithmeticDeltaCircuit N N (m N), C.Computes ∧ C.program.DivisionFree ∧
        (C.program.arithmeticCount : ℝ) ≤ A * (N : ℝ) ^ (1 - b + poweredOuterRankExponent b + ε) ∧
        (C.program.depth : ℝ) ≤ D * (Real.log (N : ℝ) ^ 2 +
          ((N : ℝ) / (m N : ℝ)) * Real.log (N : ℝ)) :=
  exists_compiledDelta_at_exponent_of_subprograms m hb hε hbudget hmLower
    (exists_deltaSubprogramBounds_for_variable_width m hb hb₁ hε hbudget hmUpper)

/-- The minimum real arithmetic work has exponent `1 - b + ω(1,b,b)`
for the standard-index Delta readouts. -/
theorem minimumDeltaWork_growth (m : ℕ → ℕ) {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1)
    (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hmLower : LowerBound (fun N => (m N : ℝ)) b)
    (hmUpper : Admissible (fun N => (m N : ℝ)) b) :
    ∃ error : ℕ → ℝ, Tendsto error atTop (𝓝 0) ∧ ∀ᶠ N : ℕ in atTop,
      (minimumDeltaWork N N (m N) : ℝ) =
        (N : ℝ) ^ (1 - b + sInf {τ | LongFirstRankBigO b τ} + error N) := by
  rw [← poweredOuterRankExponent_eq_longFirst hb]
  apply minimumDeltaWork_growth_of_upper_circuits m hb hbudget hmLower hmUpper
  intro ε hε
  obtain ⟨A, _, hA, _, hcircuits⟩ := exists_compiledDelta_at_exponent m hb hb₁ hε hbudget hmLower hmUpper
  refine ⟨A, hA, hcircuits.mono ?_⟩
  intro N hN
  obtain ⟨C, hc, _, hwork, _⟩ := hN
  exact ⟨C, hc, hwork⟩

end MatrixComplexity.DeltaRule
