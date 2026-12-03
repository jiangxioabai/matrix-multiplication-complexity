import MatrixComplexityLean.AsymptoticCosts
import MatrixComplexityLean.DeltaActiveStreaming

/-!
# The rectangular rank exponent in the Delta gate lower bound

The finite batching construction gives exact decompositions at every outer
size. Passing to the infimum of admissible rectangular exponents supplies the
exponent factor in the circuit lower bound.
-/

noncomputable section

open Filter
open scoped BigOperators

namespace MatrixComplexity.DeltaRule

open MatrixComplexity.AsymptoticCosts
open MatrixComplexity.MatrixProductVerification.AnalyticRank

/-- Exact rank at most `r` for the rectangular shape at outer size `N`. -/
abbrev ShapeRankAtMost (a : ℝ) (N r : ℕ) : Prop :=
  Nonempty (CoefficientDecomposition
    (rectangularCoefficients (I := Fin N) (J := Fin ⌈(N : ℝ) ^ a⌉₊) (K := Fin N)) (Fin r))

/-- For every positive slack the shape has decompositions within the power
bound, uniformly at all sufficiently large outer sizes. -/
def RectangularRankAdmissible (a τ : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    ∃ r : ℕ, ShapeRankAtMost a N r ∧ (r : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)

/-- Exact rank exponent of the shape `(N, ceil(N^a), N)`. -/
def rectangularRankExponent (a : ℝ) : ℝ := sInf {τ | RectangularRankAdmissible a τ}

private theorem rank_pos_of_rectangularDecomposition {m n p r : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    (h : Nonempty (CoefficientDecomposition
      (rectangularCoefficients (I := Fin m) (J := Fin n) (K := Fin p)) (Fin r))) : 0 < r := by
  obtain ⟨D⟩ := h
  by_contra! hr
  have hz : r = 0 := Nat.eq_zero_of_le_zero hr
  subst r
  let i : Fin m := ⟨0, hm⟩
  let j : Fin n := ⟨0, hn⟩
  let k : Fin p := ⟨0, hp⟩
  have he : (1 : ℝ) = 0 := by
    simpa [rectangularCoefficients] using D.computes (i, j) (j, k) (i, k)
  exact one_ne_zero he

private theorem rank_pos_of_shapeRankAtMost {a : ℝ} {N r : ℕ} (hN : 0 < N)
    (h : ShapeRankAtMost a N r) : 0 < r :=
  rank_pos_of_rectangularDecomposition hN
    (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) a)) hN h

private theorem rankAdmissible_nonneg {Ranks : ℕ → ℕ → Prop} {τ : ℝ}
    (hpos : ∀ N r, 0 < N → Ranks N r → 0 < r)
    (h : ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ∃ r : ℕ, Ranks N r ∧ (r : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)) : 0 ≤ τ := by
  have hlower : LowerBound (fun _ => 1) 0 := by
    intro ε hε
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    calc
      (N : ℝ) ^ (0 - ε) ≤ (N : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN' (sub_nonpos.mpr hε.le)
      _ = 1 := Real.rpow_zero _
  have hupper : Admissible (fun _ => 1) τ := by
    intro ε hε
    obtain ⟨C, hC, hcost⟩ := h ε hε
    refine ⟨C, hC, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ), hcost] with N hN hcostN
    obtain ⟨r, hD, hr⟩ := hcostN
    have hrpos := hpos N r (zero_lt_one.trans_le hN) hD
    exact (Nat.one_le_cast.mpr hrpos).trans hr
  exact le_of_lowerBound_of_admissible hlower hupper

/-- Every admissible rectangular rank exponent is nonnegative. -/
theorem rectangularRankAdmissible_nonneg {a τ : ℝ}
    (h : RectangularRankAdmissible a τ) : 0 ≤ τ :=
  rankAdmissible_nonneg (fun _ _ hN hD => rank_pos_of_shapeRankAtMost hN hD) h

private theorem admissible_of_shapeRank_growth {a τ C : ℝ} (hC : 0 < C)
    (hgrowth : ∀ N : ℕ, 1 < N → ∃ r : ℕ, ShapeRankAtMost a N r ∧
      (r : ℝ) ≤ C * (N : ℝ) ^ τ) : RectangularRankAdmissible a τ := by
  intro ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  obtain ⟨r, hD, hr⟩ := hgrowth N hN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from (Nat.le_succ 1).trans hN)
  refine ⟨r, hD, hr.trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  exact Real.rpow_le_rpow_of_exponent_le hN' (le_add_of_nonneg_right hε.le)

private def powerSize (b : ℝ) (N : ℕ) : ℕ := ⌈(N : ℝ) ^ b⌉₊

private theorem powerSize_tendsto {b : ℝ} (hb : 0 < b) : Tendsto (powerSize b) atTop atTop := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop.2
  intro K
  exact (tendsto_atTop.1 ht (K : ℝ)).mono fun N hN =>
    Nat.cast_le.mp (hN.trans (Nat.le_ceil ((N : ℝ) ^ b)))

private theorem le_powerSize_powerSize {a b : ℝ} (ha : 0 ≤ a) (hba : b * a = 1) (N : ℕ) :
    N ≤ powerSize a (powerSize b N) := by
  have h₁ : (N : ℝ) = ((N : ℝ) ^ b) ^ a := by
    rw [← Real.rpow_mul (Nat.cast_nonneg N), hba, Real.rpow_one]
  have h₂ : ((N : ℝ) ^ b) ^ a ≤ (powerSize b N : ℝ) ^ a :=
    Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Nat.le_ceil _) ha
  exact Nat.cast_le.mp (h₁.trans_le (h₂.trans (Nat.le_ceil _)))

private theorem powerSize_cost_le {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) {N : ℕ} (hN : 1 ≤ N) :
    (powerSize b N : ℝ) ^ t ≤ (2 : ℝ) ^ t * (N : ℝ) ^ (b * t) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hz : 0 ≤ (N : ℝ) ^ b := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hboth : (powerSize b N : ℝ) ≤ 2 * (N : ℝ) ^ b := by
    have hbase := Real.one_le_rpow hN' hb
    have hceil := (Nat.ceil_lt_add_one hz).le
    change (powerSize b N : ℝ) ≤ (N : ℝ) ^ b + 1 at hceil
    linarith
  calc
    (powerSize b N : ℝ) ^ t ≤ (2 * (N : ℝ) ^ b) ^ t :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hboth ht
    _ = (2 : ℝ) ^ t * (N : ℝ) ^ (b * t) := by
      rw [Real.mul_rpow (by norm_num) hz, ← Real.rpow_mul (Nat.cast_nonneg N)]

/-- Admissible exact rank exponents in the paper's scaling `(b,1,b)`. -/
def PoweredOuterRankAdmissible (b τ : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∃ r : ℕ,
    Nonempty (CoefficientDecomposition (rectangularCoefficients
      (I := Fin ⌈(N : ℝ) ^ b⌉₊) (J := Fin N) (K := Fin ⌈(N : ℝ) ^ b⌉₊)) (Fin r)) ∧
      (r : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)

/-- The exact rank exponent at the weights `(b,1,b)`. -/
def poweredOuterRankExponent (b : ℝ) : ℝ := sInf {τ | PoweredOuterRankAdmissible b τ}

private theorem poweredOuterRankAdmissible_nonneg {b τ : ℝ}
    (h : PoweredOuterRankAdmissible b τ) : 0 ≤ τ := by
  apply rankAdmissible_nonneg _ h
  intro N r hN hD
  have ho : 0 < powerSize b N :=
    Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) b)
  exact rank_pos_of_rectangularDecomposition ho hN ho hD

theorem RectangularRankAdmissible.to_poweredOuter {b τ : ℝ} (hb : 0 < b)
    (h : RectangularRankAdmissible (1 / b) τ) : PoweredOuterRankAdmissible b (b * τ) := by
  let a := 1 / b
  have ha : 0 < a := one_div_pos.mpr hb
  have hba : b * a = 1 := mul_div_cancel₀ _ hb.ne'
  intro ε hε
  let δ := ε / b
  have hδ : 0 < δ := div_pos hε hb
  let t := τ + δ
  have ht : 0 ≤ t := add_nonneg (rectangularRankAdmissible_nonneg h) hδ.le
  have hscale : b * t = b * τ + ε := by
    dsimp [t, δ]
    rw [mul_add, mul_div_cancel₀ _ hb.ne']
  obtain ⟨C, hC, hcost⟩ := h δ hδ
  refine ⟨C * (2 : ℝ) ^ t, by positivity, ?_⟩
  filter_upwards [(powerSize_tendsto hb).eventually hcost,
    eventually_ge_atTop (1 : ℕ)] with N hNcost hN
  obtain ⟨r, ⟨D⟩, hr⟩ := hNcost
  have hinner := le_powerSize_powerSize ha.le hba N
  refine ⟨r, ⟨restrictRectangularShape le_rfl hinner le_rfl D⟩, ?_⟩
  have hbnd := powerSize_cost_le hb.le ht hN
  rw [hscale] at hbnd
  exact hr.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbnd hC.le)

theorem PoweredOuterRankAdmissible.to_rectangular {b τ : ℝ} (hb : 0 < b)
    (h : PoweredOuterRankAdmissible b τ) : RectangularRankAdmissible (1 / b) (τ / b) := by
  let a := 1 / b
  have ha : 0 < a := one_div_pos.mpr hb
  have hab : a * b = 1 := by dsimp [a]; rw [mul_comm, mul_div_cancel₀ _ hb.ne']
  intro ε hε
  let δ := ε / a
  have hδ : 0 < δ := div_pos hε ha
  let t := τ + δ
  have ht : 0 ≤ t := add_nonneg (poweredOuterRankAdmissible_nonneg h) hδ.le
  have hscale : a * t = τ / b + ε := by
    dsimp [t, δ]
    rw [mul_add, mul_div_cancel₀ _ ha.ne']
    simp [a, div_eq_mul_inv, mul_comm]
  obtain ⟨C, hC, hcost⟩ := h δ hδ
  refine ⟨C * (2 : ℝ) ^ t, by positivity, ?_⟩
  filter_upwards [(powerSize_tendsto ha).eventually hcost,
    eventually_ge_atTop (1 : ℕ)] with N hNcost hN
  obtain ⟨r, ⟨D⟩, hr⟩ := hNcost
  have houter := le_powerSize_powerSize hb.le hab N
  refine ⟨r, ⟨restrictRectangularShape houter le_rfl houter D⟩, ?_⟩
  have hbnd := powerSize_cost_le ha.le ht hN
  rw [hscale] at hbnd
  exact hr.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbnd hC.le)

/-- Changing the outer-size parameter multiplies the exact rank exponent by
`b`. The ceilings are handled by restricting larger exact decompositions. -/
theorem poweredOuterRankExponent_eq {b : ℝ} (hb : 0 < b)
    (hsome : ∃ τ, RectangularRankAdmissible (1 / b) τ) :
    poweredOuterRankExponent b = b * rectangularRankExponent (1 / b) := by
  let U := {τ | RectangularRankAdmissible (1 / b) τ}
  let V := {τ | PoweredOuterRankAdmissible b τ}
  have hU : U.Nonempty := hsome
  have hV : V.Nonempty := by
    obtain ⟨τ, hτ⟩ := hsome
    exact ⟨b * τ, hτ.to_poweredOuter hb⟩
  have hUbelow : BddBelow U := ⟨0, fun _ hτ => rectangularRankAdmissible_nonneg hτ⟩
  have hVbelow : BddBelow V := ⟨0, fun _ hτ => poweredOuterRankAdmissible_nonneg hτ⟩
  change sInf V = b * sInf U
  apply le_antisymm
  · have hm : sInf V / b ≤ sInf U := by
      apply le_csInf hU
      intro τ hτ
      have ht : b * τ ∈ V := (show RectangularRankAdmissible (1 / b) τ from hτ).to_poweredOuter hb
      apply (div_le_iff₀ hb).2
      simpa only [mul_comm τ b] using csInf_le hVbelow ht
    simpa only [mul_comm (sInf U) b] using (div_le_iff₀ hb).1 hm
  · apply le_csInf hV
    intro τ hτ
    have ht : τ / b ∈ U := (show PoweredOuterRankAdmissible b τ from hτ).to_rectangular hb
    calc
      b * sInf U ≤ b * (τ / b) := mul_le_mul_of_nonneg_left (csInf_le hUbelow ht) hb.le
      _ = τ := mul_div_cancel₀ _ hb.ne'

variable {h s p : ℕ}

/-- The exact rank exponent gives the Delta readout gate lower bound throughout
the model of standard arithmetic gates, with the ceiling loss of one term
per parallel product. -/
theorem restrictedReadouts_rectangularExponent_gate_lowerBound {n : ℕ} (β η : ℝ)
    (P : Program (RestrictedCoordinate h s p) n) (out : RestrictedOutput h s → Fin n)
    (hregular : P.StandardRegularAt (restrictedInputBase β η))
    (hcorrect : SolvesRestrictedReadouts β η P out) (hα : β * η ^ 2 ≠ 0)
    (hlambda : 1 - β * η ^ 2 ≠ 0) (hh : 0 < h) (hs : 1 < s)
    {a : ℝ} (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ (p : ℝ)) :
    (h : ℝ) * ((s : ℝ) ^ rectangularRankExponent a - 1) ≤ 2 * (P.nonlinearCount : ℝ) := by
  let q := amortizedBatchCount h P.rankBudget
  let τ := Real.log (q : ℝ) / Real.log (s : ℝ)
  have hgrowth (N : ℕ) (hN : 1 < N) : ∃ r : ℕ, ShapeRankAtMost a N r ∧
      (r : ℝ) ≤ (P.rankBudget : ℝ) * (N : ℝ) ^ τ :=
    exists_rectangularDecomposition_of_restrictedReadouts β η P out hregular hcorrect hα hlambda
      hh hs ha hp hN
  obtain ⟨r, hD, hr⟩ := hgrowth 2 (by decide)
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (rank_pos_of_shapeRankAtMost (by decide) hD)
  have hbudget : 0 < P.rankBudget := by
    by_contra! hn
    have hzero : P.rankBudget = 0 := Nat.eq_zero_of_le_zero hn
    simpa [hzero, hrpos.not_ge] using hr
  have hq : 0 < q := by
    have hc : P.rankBudget ≤ q * h := amortizedBatchCount_capacity h P.rankBudget hh
    by_contra! hn
    have hzero : q = 0 := Nat.eq_zero_of_le_zero hn
    simpa [hzero, hbudget.not_ge] using hc
  have hω : rectangularRankExponent a ≤ τ := by
    apply csInf_le (show BddBelow {t | RectangularRankAdmissible a t} from
      ⟨0, fun t ht => rectangularRankAdmissible_nonneg ht⟩)
    exact admissible_of_shapeRank_growth (Nat.cast_pos.mpr hbudget) hgrowth
  have hsreal : (1 : ℝ) < s := by exact_mod_cast hs
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hhpos : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hlog : 0 < Real.log (s : ℝ) := Real.log_pos hsreal
  have hpow : (s : ℝ) ^ τ = q := by
    dsimp only [τ]
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hsreal), mul_comm, div_mul_cancel₀ _ hlog.ne',
      Real.exp_log hqpos]
  have hbase : (s : ℝ) ^ rectangularRankExponent a ≤ (q : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hsreal.le hω).trans_eq hpow
  have hceil : (q : ℝ) ≤ (P.rankBudget : ℝ) / h + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg _) hhpos.le)).le
  have hsmall : (s : ℝ) ^ rectangularRankExponent a - 1 ≤ (P.rankBudget : ℝ) / h :=
    (sub_le_iff_le_add).mpr (hbase.trans hceil)
  calc
    (h : ℝ) * ((s : ℝ) ^ rectangularRankExponent a - 1) ≤
        (h : ℝ) * ((P.rankBudget : ℝ) / h) := mul_le_mul_of_nonneg_left hsmall hhpos.le
    _ = P.rankBudget := mul_div_cancel₀ _ hhpos.ne'
    _ ≤ 2 * (P.nonlinearCount : ℝ) := by exact_mod_cast P.rankBudget_le_twice_nonlinearCount

/-- Correctness for the ordinary recurrence on the fixed-norm, fixed-gate
active domain suffices for the rectangular-exponent gate lower bound. -/
theorem activeBDR_rectangularExponent_gate_lowerBound {n : ℕ} (β η : ℝ) (hη : 0 ≤ η)
    (P : Program (RestrictedCoordinate h s p) n) (out : RestrictedToken h s → Fin s → Fin n)
    (hcorrect : ComputesActiveBDROn β η P out) (hα : β * η ^ 2 ≠ 0)
    (hlambda : 1 - β * η ^ 2 ≠ 0) (hh : 0 < h) (hs : 1 < s)
    {a : ℝ} (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ (p : ℝ)) :
    (h : ℝ) * ((s : ℝ) ^ rectangularRankExponent a - 1) ≤ 2 * (P.nonlinearCount : ℝ) := by
  obtain ⟨hregular, hreadouts⟩ := computesActiveBDROn_satisfies_restriction β η hη P out hcorrect
  exact restrictedReadouts_rectangularExponent_gate_lowerBound β η P _ hregular hreadouts
    hα hlambda hh hs ha hp

end MatrixComplexity.DeltaRule
