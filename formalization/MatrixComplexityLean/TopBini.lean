import MatrixComplexityLean.TopEmbedding
import MatrixComplexityLean.CoefficientAsymptoticSum
import MatrixComplexityLean.WeightedProductWork

/-! # Bini's inequality for three independent rectangular weights -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


open DeltaRule DeltaRule.RectangularRankPowerProgram AsymptoticCosts

variable {m b n r g d : ℕ} {α β γ : ℝ}

abbrev ω := rankOmega 1 1 1

theorem two_le_omega : 2 ≤ ω := by
  simpa [one_add_one_eq_two] using
    (omega_pairs (show (0:ℝ) ≤ 1 by norm_num) zero_le_one zero_le_one).1

theorem schonhage (hg : 0 < g) (hb : 1 < b)
    (h : Border (products g b b b) r) : (g:ℝ) * (b:ℝ)^ω ≤ (r:ℝ) := by
  unfold ω
  rw [rankOmega_unitOuter zero_le_one]
  exact equalRectangular_borderRank_sum hg hb zero_le_one (by simp) h

theorem remove_overhead {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (D : ℕ)
    (h : ∀ k : ℕ, 0 < k → a^k ≤ ((k:ℝ)+1)^D * y^k) : a ≤ y := by
  have h0 : 0 < y := hy.lt_of_ne (by intro he; have := h 1 (by decide); simp [← he] at this; linarith)
  by_contra! he
  have hq : 1 < a/y := (one_lt_div h0).mpr he
  have hq0 := zero_lt_one.trans hq
  obtain ⟨k,hk,hl⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) D hq).bound
      (show (0:ℝ) < 1/(2*2^D) by positivity))).exists
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hle : (k:ℝ)^D ≤ 1/(2*2^D)*(a/y)^k := by
    simpa [Real.norm_eq_abs,abs_of_pos ha,abs_of_pos h0] using hl
  have hu : (a/y)^k ≤ (2:ℝ)^D*(k:ℝ)^D := by
    rw [div_pow,← mul_pow]
    exact (div_le_iff₀ (by positivity)).mpr
      ((h k hk).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)))
  have hm := mul_le_mul_of_nonneg_left hle (show (0:ℝ) ≤ 2^D by positivity)
  have hh : (2:ℝ)^D*(1/(2*2^D)*(a/y)^k) = (a/y)^k/2 := by field_simp
  linarith [pow_pos hq0 k]

theorem border_finite (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ)
    (hd : 1 < d) (h : Border (products 1 m b n) r)
    (hu : (d:ℝ)^α ≤ m) (hv : (d:ℝ)^β ≤ b) (hw : (d:ℝ)^γ ≤ n) :
    (d:ℝ)^rankOmega α β γ ≤ r := by
  let D := Fintype.card (BatchCoefficientCoordinates 1 m b n)
  have hd0 : 0 < (d:ℝ) := by positivity
  apply remove_overhead (by positivity) (by positivity) D
  intro k hk
  have hp := coefficientTensorPower_rankAtMost_of_mem_closure
    (show batchProductCoefficients 1 m b n ∈ closure {T | CoefficientRankAtMost T r} from h) k
  obtain ⟨A⟩ := exactBatch_of_coefficientTensorPower_rank hp
  let z : Fin (1^k) := ⟨0,by simp⟩
  let E : RectangularDecomposition (m^k) (b^k) (n^k) ((k+1)^D*r^k) :=
    ⟨fun t x => A.left t (z,x), fun t y => A.right t (z,y), fun t v => A.output t (z,v),
      fun x y v => by simpa [independentCopies] using A.computes (z,x) (z,y) (z,v)⟩
  have he (w : ℝ) (l : ℕ) (h' : (d:ℝ)^w ≤ l) : ((d^k:ℕ):ℝ)^w ≤ ↑(l^k) := by
    rw [Nat.cast_pow,Nat.cast_pow,← Real.rpow_pow_comm hd0.le]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hd0.le _) h' _
  have ht := omega_finite ha hb hc (one_lt_pow₀ hd hk.ne') E
    (he _ _ hu) (he _ _ hv) (he _ _ hw)
  simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    ← Real.rpow_pow_comm hd0.le] using ht

end MatrixComplexity.BatchedTop1
