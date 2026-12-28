import MatrixComplexityLean.SoftmaxDeadline

/-!
# Fixed-instance randomized RAM semantics

A finite random tape contains the preprocessing coins and a separate
online prefix. For one sweep, use the same two tapes, rewound to their
starts, for all blocks and calls. A block is built once. Online writes
are logged and rolled back. Each call consequently has the prescribed
marginal, regardless of all the other calls. Only different *sweeps*
need fresh tapes.

A time bound on a class is pointwise in the vocabulary, query and cap.
It bounds all finite partial sums of the time tails. This is the
tail-sum definition of an upper bound on an expected integer cost and
does not bound the running time on each random tape.
-/

noncomputable section
namespace MatrixComplexity.SoftmaxSampling.OV

open Filter

structure Tapes where
  support : Finset ℕ
  weight : ℕ → ℝ
  nn : ∀ i, 0 ≤ weight i
  total : ∑ i ∈ support, weight i = 1

def Tapes.prob (U : Tapes) (E : ℕ → Prop) : ℝ := by
  classical
  exact ∑ i ∈ U.support.filter E, U.weight i

theorem Tapes.mono (U : Tapes) {E F : ℕ → Prop} (h : ∀ z, E z → F z) :
    U.prob E ≤ U.prob F := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, h _ (Finset.mem_filter.mp hi).2⟩
  · exact fun i _ _ => U.nn i

theorem Tapes.bounds (U : Tapes) (E : ℕ → Prop) : 0 ≤ U.prob E ∧ U.prob E ≤ 1 := by
  classical
  refine ⟨Finset.sum_nonneg (fun i _ => U.nn i), ?_⟩
  rw [← U.total]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun i _ _ => U.nn i)

theorem Tapes.impossible (U : Tapes) {E : ℕ → Prop} (h : ∀ z, ¬ E z) :
    U.prob E = 0 := by
  classical
  simp [prob, h]

/-- An observation of a single time-limited invocation. The first natural
argument is the deadline and the second encodes the random tapes. The
bound on index construction is worst case. -/
structure Index where
  law : IndexLaw
  bill : Bill
  tapes : ℕ → ℕ → Tapes
  run : {I J : Type} → [Fintype I] → [Fintype J] →
    Vocabulary I J → Query J → ℕ → ℕ → ℕ → Option I

variable {I J : Type} [Fintype I] [Fintype J]

def fires (P : Index) (W : Vocabulary I J) (y : Query J) (B : ℕ)
    (E : Finset I) (t z : ℕ) : Prop := ∃ i ∈ E, P.run W y B t z = some i

def timeout (P : Index) (W : Vocabulary I J) (y : Query J) (B t : ℕ) : ℝ :=
  (P.tapes (Fintype.card I) t).prob (fun z => P.run W y B t z = none)

/-- The event sandwich specifies the coupling to the eventual output.
Removing the time cap can add only tapes on which the clock expired. -/
structure Expected (P : Index) (W : Vocabulary I J) (y : Query J) (B : ℕ) : Prop where
  prefixes : Antitone (timeout P W y B)
  mean : ∀ t, ∑ s ∈ Finset.range t, timeout P W y B s ≤ P.bill.online (Fintype.card I)
  coupling : ∀ E : Finset I, ∀ t : ℕ,
    let p := (P.tapes (Fintype.card I) t).prob (fires P W y B E t)
    p ≤ ∑ i ∈ E, P.law.answer W y B i ∧
    (∑ i ∈ E, P.law.answer W y B i) ≤ p + timeout P W y B t

theorem Expected.markov {P : Index} {W : Vocabulary I J} {y : Query J} {B t : ℕ}
    (H : Expected P W y B) {θ : ℝ} (ht : 0 < t)
    (h : P.bill.online (Fintype.card I) ≤ θ * t) : timeout P W y B t ≤ θ := by
  apply (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr ht : (0:ℝ) < t)).mp
  rw [mul_comm _ (t:ℝ)]
  calc
    _ = ∑ _s ∈ Finset.range t, timeout P W y B t := by simp
    _ ≤ ∑ s ∈ Finset.range t, timeout P W y B s := Finset.sum_le_sum fun s hs =>
      H.prefixes (Finset.mem_range.mp hs).le
    _ ≤ _ := (H.mean t).trans h

def reports (P : Index) (W : Vocabulary I J) (y : Query J) (B : ℕ)
    (E : Finset I) (t : ℕ) : ℕ → Prop :=
  fires P (W.pad (Padded I J)) (y.pad (Padded I J)) B E t

def Paid (P : Index) (W : Vocabulary I J) (y : Query J) (B : ℕ) : Prop :=
  Expected P (W.pad (Padded I J)) (y.pad (Padded I J)) B

theorem designated_call (P : Index) (W : Vocabulary I J) (y : Query J) (B : ℕ)
    (E : Finset I) (H : Paid P W y B) {v : ℕ} (hv : Fintype.card I = v)
    (d : Clock) {θ : ℝ} (h : P.bill.online v ≤ θ * d.limit v)
    (hq : 3*θ ≤ ∑ i ∈ E, paddedAnswer P.law W y B i) :
    2*θ ≤ (P.tapes v (d.limit v)).prob (reports P W y B E (d.limit v)) := by
  subst v
  have ht := Expected.markov H (d.limit_pos _) h
  have hu := (Expected.coupling H E (d.limit (Fintype.card I))).2
  unfold paddedAnswer at hq
  unfold reports
  linarith

/-- One-sided acceptance with independent restarts of the entire sweep. -/
def accepts (U : Tapes) (E : ℕ → Prop) (r : ℕ) : ℝ := 1 - (1 - U.prob E)^r

def Decides (q : Prop) (p : ℝ) : Prop := (q → 2 / 3 ≤ p) ∧ (¬ q → p ≤ 1 / 3)

theorem amplification {θ : ℝ} (ht : 0 < θ) (hhalf : 2*θ ≤ 1) :
    ∃ r : ℕ, ∀ (q : Prop) (U : Tapes) (E : ℕ → Prop),
      (¬ q → ∀ z, ¬ E z) → (q → 2*θ ≤ U.prob E) → Decides q (accepts U E r) := by
  obtain ⟨r,hr⟩ := exists_nat_gt (1/θ)
  have h : 1 ≤ (r:ℝ) * θ := ((div_lt_iff₀ ht).mp hr).le
  refine ⟨r, fun q U E hno hyes => ⟨fun hy => ?_, fun hn => ?_⟩⟩
  · have hpow := pow_le_pow_left₀ (sub_nonneg.mpr (U.bounds E).2)
      (sub_le_sub_left (hyes hy) 1) r
    unfold accepts
    linarith [repeated_failure_lt_third θ ht hhalf r h]
  · simp [accepts, U.impossible (hno hn)]
    <;> norm_num

end MatrixComplexity.SoftmaxSampling.OV
