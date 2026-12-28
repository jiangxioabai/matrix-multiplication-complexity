import MatrixComplexityLean.PolynomialAttentionFeatureCircuits
import MatrixComplexityLean.GrowthLimsup

/-! # The two evaluation orders at polynomial widths -/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention

open CircuitWork AsymptoticCosts DeltaRule Filter
open MatrixProductVerification.ReverseCompiler

variable {N d r σ : ℕ} {a : ℝ}

def width (a : ℝ) (N : ℕ) := ⌈(N:ℝ)^a⌉₊

def numeratorCost (r : ℕ) (a : ℝ) (N : ℕ) := (B N (width a N) r : ℝ)
def cost (r : ℕ) (a : ℝ) (N : ℕ) := (C N (width a N) r : ℝ)
def gamma (r : ℕ) (a : ℝ) := logExponent (cost r a)

/-- The two rectangular exponents use the common conventions (1,a,1)
and (1,σa,σa), with a rank decomposition cyclically rotated as needed. -/
def upper (σ : ℕ) (a : ℝ) := min (rectangularRankExponent a)
    (poweredOuterRankExponent ((σ:ℝ)*a))

theorem score_order (r : ℕ) (ha : 0 ≤ a) :
    Admissible (numeratorCost r a) (rectangularRankExponent a) := by
  have hn := (PowerGrowth.nat.mul PowerGrowth.nat).upper.weaken
    (show (1:ℝ)+1 ≤ rectangularRankExponent a by linarith [two_le_rectangularRankExponent ha])
  have hu := (cyclicWork_upper ha).add
    (hn.scale (show 0 < (taylorCost r:ℝ)+2 by positivity))
  apply hu.reduce
  filter_upwards with N
  have hb : (B N (width a N) r:ℝ) ≤ (scoreWork N (width a N) r : ℝ) :=
    Nat.cast_le.mpr (minimumDF_le (df_scores N (width a N) r))
  refine hb.trans_eq ?_
  unfold scoreWork width
  push_cast
  ring

def featureSize (σ : ℕ) (a : ℝ) (N : ℕ) := width a N ^ σ

theorem featureSize_growth (σ : ℕ) (ha : 0 ≤ a) :
    PowerGrowth (fun N => (featureSize σ a N:ℝ)) ((σ:ℝ)*a) := by
  rw [mul_comm]
  simpa only [featureSize, width, Nat.cast_pow] using (PowerGrowth.ceil_pow ha).pow σ

theorem featureSize_covers (hσ : 0 < σ) (ha : 0 < a) (hN : 1 ≤ N) :
    N ≤ ⌈(featureSize σ a N : ℝ)^(1/((σ:ℝ)*a))⌉₊ := by
  have hb : 0 < (σ:ℝ)*a := by positivity
  have h : (N:ℝ)^((σ:ℝ)*a) ≤ featureSize σ a N := by
    rw [mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast, featureSize, Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ?_ (Nat.le_ceil _)
  have ht := Real.rpow_le_rpow (by positivity) h (one_div_pos.mpr hb).le
  rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hb.ne', Real.rpow_one] at ht

theorem feature_order (hσ : 0 < σ) (ha : 0 < a) :
    Admissible (numeratorCost (2*σ) a) (poweredOuterRankExponent ((σ:ℝ)*a)) := by
  let b := (σ:ℝ)*a
  let M := featureSize σ a
  let W := fun N => cyclicWork (M N) ⌈(M N:ℝ)^(1/b)⌉₊
  have hb : 0 < b := by unfold b; positivity
  have hM := featureSize_growth σ ha.le
  have hw : Admissible (fun N => (W N:ℝ)) (poweredOuterRankExponent b) := by
    rw [poweredOuterRankExponent_eq hb ⟨_, rectangularRankAdmissible_entrywise (one_div_pos.mpr hb).le⟩]
    exact cyclicWork_variable hM hb (one_div_pos.mpr hb).le
  have hn := (PowerGrowth.nat.mul hM).upper.weaken (one_add_le_poweredOuterRankExponent hb)
  have hn' := PowerGrowth.nat.upper.weaken (show 1 ≤ poweredOuterRankExponent b from
    (le_add_of_nonneg_right hb.le).trans (one_add_le_poweredOuterRankExponent hb))
  have hu := (((hw.scale (show (0:ℝ) < 2 by norm_num)).add
    (hn.scale (show (0:ℝ)<4*σ+3 by positivity))).scale (show (0:ℝ)<2*σ+1 by positivity)).add
      (hn'.scale (show (0:ℝ)<(2*σ+1)*2 by positivity))
  apply hu.reduce
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hd : 1 ≤ width a N := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hN) _)
  have hsize : N ≤ ⌈(M N:ℝ)^(1/b)⌉₊ := featureSize_covers hσ ha hN
  obtain ⟨hA,hB,hC⟩ := cyclicWork_spec (M N) ⌈(M N:ℝ)^(1/b)⌉₊
  have hcy : Cyclic (M N) N (W N) :=
    ⟨hA.restrict le_rfl hsize le_rfl,hB.restrict hsize le_rfl le_rfl,hC.restrict le_rfl le_rfl hsize⟩
  have hc : (B N (width a N) (2*σ):ℝ) ≤ (featureWork N (M N) σ (W N):ℝ) :=
    Nat.cast_le.mpr (minimumDF_le (df_features (σ := σ) hd le_rfl hcy))
  refine hc.trans_eq ?_
  unfold featureWork momentWork
  dsimp only [M]
  push_cast
  ring

theorem numerator_upper (hσ : 0 < σ) (ha : 0 < a) :
    Admissible (numeratorCost (2*σ) a) (upper σ a) :=
  (score_order _ ha.le).both (feature_order hσ ha)

theorem normalized_upper {u : ℝ} (hr : Even r) (h : Admissible (numeratorCost r a) u) :
    Admissible (cost r a) u := by
  apply (h.scale (show (0:ℝ)<4 by norm_num)).reduce
  filter_upwards [eventually_ge_atTop 2] with N hN
  letI : NeZero N := ⟨by omega⟩
  have hC : C N (width a N) r ≤ 2*B N (width a N) r + N :=
    minimumEAC_le (global_of_numerator hr (B_attained _ _ _))
  have hB := numerator_value_cost hN (B_attained N (width a N) r)
  change (C N (width a N) r:ℝ) ≤ 4*(B N (width a N) r:ℝ)
  exact_mod_cast (show C N (width a N) r ≤ 4*B N (width a N) r by omega)

theorem cost_pos (hr : Even r) (hr' : 1 ≤ r) (a : ℝ) :
    ∀ᶠ N in atTop, 1 ≤ cost r a N := by
  filter_upwards [eventually_ge_atTop 2] with N hN
  letI : NeZero N := ⟨by omega⟩
  have hf := attention_fanin (N := N) (b := 0) hN hr hr' univ_mem (C_attained hr (width a N))
  exact Nat.one_le_cast.mpr (by omega)

/-- Theorem 6.1 with actual arithmetic programs. The output circuit
consists of the two displayed copies of one division-free program and
a final layer of N divisions. -/
theorem two_evaluation_orders (hσ : 0 < σ) (ha : 0 < a) :
    Admissible (cost (2*σ) a) (upper σ a) ∧
    ∀ ε > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      ∃ c : Code (Inputs N (width a N)) (Fin N), c.DivisionFree ∧
        ((compileNormalizedAttention c).arithmeticCount:ℝ) ≤ (N:ℝ)^(upper σ a + ε) ∧
        ∀ z, (compileNormalizedAttention c).RegularAt z ∧
          (compileNormalizedAttention c).value z = attention N (width a N) (2*σ) z := by
  have hr : Even (2*σ) := even_two_mul _
  have h := numerator_upper hσ ha
  refine ⟨normalized_upper hr h,?_⟩
  intro ε he
  filter_upwards [eventually_ge_atTop 2,
    eventually_le_rpow_of_admissible (h.scale (show (0:ℝ)<4 by norm_num)) he] with N hN hb
  letI : NeZero N := ⟨by omega⟩
  let d := width a N
  obtain ⟨c,hw,hd,hv⟩ := B_attained N d (2*σ)
  let scoreQK := fun (z : Data (Rows N d ⊕ Rows N d)) i j =>
    ∑ k : Fin d, z (.inl (i,k)) * z (.inr (j,k))
  have hnum : ∀ z i, c.value z i = ∑ j, expTaylor (2*σ) (scoreQK (z ∘ Sum.inl) i j) * z (.inr j) :=
    fun z i => congrFun (hv z trivial).2 i
  obtain ⟨hs,hrg,heq⟩ := compileNormalizedAttention_spec hr c (hd rfl) scoreQK hnum
  refine ⟨c,hd rfl,?_ , fun z => ⟨hrg z,funext (heq z)⟩⟩
  have hn := numerator_value_cost hN (B_attained N d (2*σ))
  refine le_trans ?_ hb
  change _ ≤ 4*(B N d (2*σ):ℝ)
  exact_mod_cast (show (compileNormalizedAttention c).arithmeticCount ≤ 4*B N d (2*σ) by omega)

end MatrixComplexity.ExactPolynomialAttention
