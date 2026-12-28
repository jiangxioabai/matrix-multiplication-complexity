import MatrixComplexityLean.SoftmaxTrials

/-!
# Uniform programs for Hypothesis 2.1

We use costed subroutine semantics. The native libraries range over
uniform randomized word RAM routines, not over advice depending on N.
An index includes its worst-case build bill. A deterministic generator
includes its time to enumerate the entire family. Additional program
constructors spell out the two loops used in the proof. Their acceptance
probabilities and charges are definitions. No success or speed property
of either program is part of the RAM interface.

Tapes are read lazily and replayed. Subroutine writes can be undone
by recording one address and old word per write. Work below is an
upper accounting in units of word operations, up to fixed factors.
The fourth power of 1 + log N allows for building padded rows, reading
queries, verifying the score, and integer control arithmetic. The
vocabulary sizes are polynomial in N with fixed positive exponents.
The logarithmic word sizes are therefore comparable.
-/

noncomputable section
namespace MatrixComplexity.SoftmaxSampling.OV

open Filter RationalSampling

def sourceDim (c : ℝ) (N : ℕ) := ⌈c * Real.logb 2 N⌉₊
abbrev Input (c : ℝ) (N : ℕ) := Fin N → Fin (sourceDim c N) → Bool

theorem source_fits (c : ℝ) (hc : 1 ≤ c) (N : ℕ) (hN : 0 < N) :
    sourceDim c N ≤ ⌈c⌉₊ * width N := by
  have hl : Real.logb 2 N ≤ width N := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr hN), Real.rpow_natCast]
    exact_mod_cast (show N ≤ 2 ^ width N from le_cover _)
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hl (by linarith : (0:ℝ) ≤ c)).trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))

/-- An external deterministic, uniform transducer with a list of advice
indices. It is allowed to use vacuous thresholds on the finite prefix. -/
structure Generator (c : ℝ) where
  count : ℕ → ℕ
  dim : ℕ → ℕ
  work : ℕ → ℝ
  output : ∀ N, ∀ X Y : Input c N, MaxIPGapFamily (Fin (count N)) (Fin (dim N)) X Y

/-- Quantitative specialization of Chen (2020), Lemma 3.3, factor 2.
The gap is measured in unnormalized Boolean inner products. -/
def Gap {c : ℝ} (G : Generator c) (μ : ℝ) : Prop :=
  ∃ (C k : ℕ) (A : ℝ), 0 < A ∧ ∀ᶠ N : ℕ in atTop,
    (G.count N:ℝ) ≤ A * (N:ℝ)^μ ∧ G.dim N ≤ C * width N ∧
    G.work N ≤ A * (N:ℝ)^(1+μ) * (1+Real.log N)^k ∧
    ∀ X Y : Input c N, let F := G.output N X Y
      (width N:ℤ) ≤ 4 * (F.high - F.low)

/-- Observable semantics of an offline program. Work bounds every tape. -/
structure Offline (c : ℝ) where
  yes : ∀ N, Input c N → Input c N → ℝ
  work : ℕ → ℝ

structure RAM where
  native : ∀ c, Offline c → Prop
  indexed : Index → Prop
  transducer : ∀ c, Generator c → Prop

def Chen33 (M : RAM) : Prop :=
  ∀ (c μ : ℝ), 1 ≤ c → 0 < μ → μ ≤ 1 →
    ∃ G : Generator c, M.transducer c G ∧ Gap G μ

def total (T : Bill) (v : ℕ → ℕ) (h r : ℕ) (advice : ℕ → ℕ) (gen : ℕ → ℝ) (N : ℕ) :=
  ((r:ℝ)+1) * (gen N + (advice N:ℝ) * ((1+Real.log N)^4 * sweep T N h (v N)))

def greedyProgram (c : ℝ) (P : Index) (h : ℕ) (d : Clock) (runs : ℕ) : Offline c where
  work := total (P.bill.stop d) (fun N => 4 * blockSize N h) h runs (fun _ => 1) (fun _ => 0)
  yes N X Y := if hn : 0 < N then
    let m := blockSize N h
    let v := 4*m
    accepts (P.tapes v (d.limit v)) (greedySweep P hn m d X Y) runs
    else 0

def sampleProgram {c : ℝ} (G : Generator c) (P : Index) (h b e : ℕ) (d : Clock)
    (runs : ℕ) : Offline c where
  work := total (P.bill.stop d) (fun N => taggedSize N h b e) h runs G.count G.work
  yes N X Y := if hn : 0 < N then
    let v := taggedSize N h b e
    accepts (P.tapes v (d.limit v))
      (sampledSweep P hn (blockSize N h) (replication N h b e) d (G.output N X Y)) runs
    else 0

/-- The native case includes unrestricted uniform algorithms.
The other two cases are straight-line control instructions with fixed
integer parameters and calls to the native library. -/
inductive Uniform (M : RAM) (c : ℝ) : Offline c → Prop
  | native (A : Offline c) (h : M.native c A) : Uniform M c A
  | greedy (P : Index) (hp : M.indexed P) (h : ℕ) (hh : 0 < h)
      (d : Clock) (r : ℕ) : Uniform M c (greedyProgram c P h d r)
  | sampled (G : Generator c) (hg : M.transducer c G)
      (P : Index) (hp : M.indexed P) (h b e : ℕ) (hh : 0 < h) (hb : b < e)
      (d : Clock) (r : ℕ) : Uniform M c (sampleProgram G P h b e d r)

def Time (w : ℕ → ℝ) (ξ : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, w N ≤ D * (N:ℝ)^(2-ξ)

def Solves {c : ℝ} (A : Offline c) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ X Y : Input c N, Decides (orthogonalPair X Y) (A.yes N X Y)

/-- Finite exceptional sizes may be handled by exhaustive search. -/
def rOVC (M : RAM) : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∃ c : ℝ, 1 ≤ c ∧
    ¬ ∃ A : Offline c, Uniform M c A ∧ Solves A ∧ Time A.work ξ

theorem total_time {T : Bill} {h : ℕ} {v : ℕ → ℕ} {s : ℝ} (hs : Saves T h v s)
    (r : ℕ) (advice : ℕ → ℕ) (gen : ℕ → ℝ) (k : ℕ) {A : ℝ} (hA : 0 < A)
    (hG : ∀ᶠ N : ℕ in atTop, (advice N:ℝ) ≤ A * (N:ℝ)^(s/2) ∧
      gen N ≤ A * (N:ℝ)^(1+s/2) * (1+Real.log N)^k) :
    Time (total T v h r advice gen) (s/2) := by
  obtain ⟨hpos, hsmall, hsave⟩ := hs
  obtain ⟨D,hD,hD'⟩ := hsave 4
  refine ⟨((r:ℝ)+1) * (A * 2^k + A * D), by positivity, ?_⟩
  have tlog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (polylog_absorbed hpos k)
  filter_upwards [eventually_ge_atTop 1, hG, tlog, hD'] with N hN ht hl hw
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0:ℝ) < N := by linarith
  have hgen : gen N ≤ A * 2^k * (N:ℝ)^(2-s/2) := by
    calc
      _ ≤ A * (N:ℝ)^(1+s/2) * ((2:ℝ)^k * (N:ℝ)^s) := ht.2.trans
        (mul_le_mul_of_nonneg_left hl (by positivity))
      _ = A * 2^k * (N:ℝ)^(1+s/2+s) := by rw [Real.rpow_add h0 (1+s/2) s]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1
        (by linarith)) (by positivity)
  unfold total
  rw [mul_assoc ((r:ℝ)+1), add_mul (A * 2^k) (A*D)]
  apply mul_le_mul_of_nonneg_left (add_le_add hgen ?_) (by positivity)
  rw [mul_assoc A D]
  refine le_trans (mul_le_mul_of_nonneg_right ht.1
    (mul_nonneg (by positivity) (sweep_nonneg ..))) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hw hA.le

end MatrixComplexity.SoftmaxSampling.OV
