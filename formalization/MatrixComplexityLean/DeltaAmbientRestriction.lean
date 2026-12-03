import MatrixComplexityLean.DeltaExactRankExponent
import MatrixComplexityLean.DeltaInputSubstitution

/-!
# Inactive dimensions and trailing tokens in the Delta restriction

Embed the active stream in a larger row space, channel space, and time
budget. Every additional input is fixed, and trailing tokens occur after
the selected readouts. The scalar circuit restriction preserves its cost.
-/

noncomputable section

open scoped BigOperators

namespace MatrixComplexity.DeltaRule

open MatrixComplexity.MatrixProductVerification.AnalyticRank

abbrev AmbientToken (h s extraTokens : ℕ) := RestrictedToken h s ⊕ Fin extraTokens
abbrev AmbientRow (s p extraRows : ℕ) := RestrictionRow s p ⊕ Fin extraRows
abbrev AmbientChannel (s extraChannels : ℕ) := Fin s ⊕ Fin extraChannels

/-- The complete stream places all inactive tokens after the active schedule. -/
def ambientSchedule (h s extraTokens : ℕ) : List (AmbientToken h s extraTokens) :=
  (activeSchedule h s).map Sum.inl ++ (List.finRange extraTokens).map Sum.inr

theorem ambientSchedule_length (h s extraTokens : ℕ) :
    (ambientSchedule h s extraTokens).length = s * (2 * h + 1) + extraTokens := by
  simp [ambientSchedule, activeSchedule_length]

theorem ambientRow_card (s p extraRows : ℕ) :
    Fintype.card (AmbientRow s p extraRows) = 2 * s + p + extraRows := by
  simp only [AmbientRow, RestrictionRow, Fintype.card_sum, Fintype.card_fin]
  omega

theorem ambientChannel_card (s extraChannels : ℕ) :
    Fintype.card (AmbientChannel s extraChannels) = s + extraChannels := by
  simp [AmbientChannel, Fintype.card_sum]

/-- Scalar coordinates of a stream with additional rows, channels and tokens. -/
inductive AmbientCoordinate (h s p extraTokens extraRows extraChannels : ℕ)
  | key (token : AmbientToken h s extraTokens) (row : AmbientRow s p extraRows)
  | query (token : AmbientToken h s extraTokens) (row : AmbientRow s p extraRows)
  | value (token : AmbientToken h s extraTokens) (channel : AmbientChannel s extraChannels)
  | gate (token : AmbientToken h s extraTokens)

variable {h s p extraTokens extraRows extraChannels : ℕ}

private abbrev paddingRow (hs : 0 < s) : AmbientRow s p extraRows :=
  .inl (.inl ⟨0, hs⟩)

/-- Copy the active input coordinates, extend them by zeros, and use fixed
unit-coordinate keys and zero queries and values at the trailing tokens. -/
def ambientInputSubstitution (β η : ℝ) (hs : 0 < s) :
    AmbientCoordinate h s p extraTokens extraRows extraChannels → ℝ ⊕ RestrictedCoordinate h s p
  | .key (.inl token) (.inl row) => .inr (.key token row)
  | .key (.inl _) (.inr _) => .inl 0
  | .key (.inr _) row => .inl (η * coordinateVector (paddingRow hs) row)
  | .query (.inl token) (.inl row) => .inr (.query token row)
  | .query _ _ => .inl 0
  | .value (.inl token) (.inl c) => .inr (.value token c)
  | .value _ _ => .inl 0
  | .gate (.inl token) => .inr (.gate token)
  | .gate (.inr _) => .inl β

/-- Every token in the larger domain has the promised gate and key norm. -/
def AmbientFixedKeyGateDomain (β η : ℝ) :
    Set (AmbientCoordinate h s p extraTokens extraRows extraChannels → ℝ) :=
  {input | ∀ token, input (.gate token) = β ∧
    ‖(WithLp.toLp 2 (fun row => input (.key token row)) :
      EuclideanSpace ℝ (AmbientRow s p extraRows))‖ = η}

/-- Every input from the active domain gives an input in the larger domain. -/
theorem substitutedInput_mem_ambientDomain (β η : ℝ) (hη : 0 ≤ η) (hs : 0 < s)
    (input : RestrictedCoordinate h s p → ℝ) (hi : input ∈ FixedKeyGateDomain β η) :
    substitutedInput (ambientInputSubstitution (extraTokens := extraTokens) (extraRows := extraRows)
      (extraChannels := extraChannels) β η hs) input ∈ AmbientFixedKeyGateDomain β η := by
  intro token
  cases token with
  | inl t =>
    refine ⟨(hi t).1, ?_⟩
    apply (sq_eq_sq₀ (norm_nonneg _) hη).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    have hnorm := congrArg (fun x : ℝ => x ^ 2) (hi t).2
    rw [EuclideanSpace.real_norm_sq_eq] at hnorm
    simpa [Fintype.sum_sum_type, substitutedInput, ambientInputSubstitution] using hnorm
  | inr t =>
    refine ⟨rfl, ?_⟩
    let r : AmbientRow s p extraRows := paddingRow hs
    have hk : (fun row => substitutedInput (ambientInputSubstitution β η hs) input
          (.key (.inr t) row : AmbientCoordinate h s p extraTokens extraRows extraChannels)) =
        normalizedKey η r 0 0 := by
      funext row
      simp [substitutedInput, ambientInputSubstitution, r]
    rw [hk]
    exact normalizedKey_norm η hη r 0 (by simp) 0

abbrev AmbientState (s p extraRows extraChannels : ℕ) :=
  AmbientRow s p extraRows → AmbientChannel s extraChannels → ℝ

/-- One ordinary Delta update in all of the ambient coordinates. -/
def ambientUpdate (input : AmbientCoordinate h s p extraTokens extraRows extraChannels → ℝ)
    (S : AmbientState s p extraRows extraChannels) (t : AmbientToken h s extraTokens) :
    AmbientState s p extraRows extraChannels := fun i c =>
  S i c + (input (.gate t) * input (.key t i)) *
    (input (.value t c) - ∑ k, input (.key t k) * S k c)

private def projectState (S : AmbientState s p extraRows extraChannels) : RowArray ℝ s p :=
  fun i c => S (.inl i) (.inl c)

private theorem ambientUpdate_project (β η : ℝ) (hs : 0 < s) (input : RestrictedCoordinate h s p → ℝ)
    (S : AmbientState s p extraRows extraChannels) (t : RestrictedToken h s) :
    projectState (ambientUpdate (substitutedInput
      (ambientInputSubstitution (extraTokens := extraTokens) β η hs) input) S (.inl t)) =
        activeUpdate input (projectState S) t := by
  funext i c
  simp [projectState, ambientUpdate, activeUpdate, substitutedInput, ambientInputSubstitution,
    Fintype.sum_sum_type]

private theorem ambientFold_project (β η : ℝ) (hs : 0 < s) (input : RestrictedCoordinate h s p → ℝ)
    (S : AmbientState s p extraRows extraChannels) (tokens : List (RestrictedToken h s)) :
    projectState (tokens.foldl (fun T t => ambientUpdate (substitutedInput
      (ambientInputSubstitution (extraTokens := extraTokens) β η hs) input) T (.inl t)) S) =
        tokens.foldl (activeUpdate input) (projectState S) := by
  induction tokens generalizing S with
  | nil => rfl
  | cons t tokens ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, ambientUpdate_project]

/-- State at an ambient token. All extra tokens follow the active schedule. -/
def ambientStateAt (input : AmbientCoordinate h s p extraTokens extraRows extraChannels → ℝ) :
    AmbientToken h s extraTokens → AmbientState s p extraRows extraChannels
  | .inl t => (activeTokenPrefix t).foldl (fun S token => ambientUpdate input S (.inl token)) 0
  | .inr j =>
    let S := (activeSchedule h s).foldl (fun S token => ambientUpdate input S (.inl token)) 0
    ((List.finRange extraTokens).take (j.val + 1)).foldl
      (fun S token => ambientUpdate input S (.inr token)) S

/-- The post-update readout at an ambient token and channel. -/
def ambientReadoutAt (input : AmbientCoordinate h s p extraTokens extraRows extraChannels → ℝ)
    (t : AmbientToken h s extraTokens) (c : AmbientChannel s extraChannels) : ℝ :=
  ∑ k, input (.query t k) * ambientStateAt input t k c

/-- The extra rows, channels, and trailing tokens leave every active readout unchanged. -/
theorem ambientReadoutAt_of_substitutedInput (β η : ℝ) (hs : 0 < s)
    (input : RestrictedCoordinate h s p → ℝ) (t : RestrictedToken h s) (c : Fin s) :
    ambientReadoutAt (substitutedInput (ambientInputSubstitution (extraTokens := extraTokens)
      (extraRows := extraRows) (extraChannels := extraChannels) β η hs) input) (.inl t) (.inl c) =
        activeReadoutAt input t c := by
  let input' := substitutedInput (ambientInputSubstitution (extraTokens := extraTokens)
    (extraRows := extraRows) (extraChannels := extraChannels) β η hs) input
  have hstate : projectState (ambientStateAt input' (.inl t)) = activeStateAt input t := by
    rw [ambientStateAt, activeStateAt_eq_foldl]
    exact ambientFold_project β η hs input 0 (activeTokenPrefix t)
  unfold ambientReadoutAt activeReadoutAt
  rw [Fintype.sum_sum_type]
  simp only [substitutedInput, ambientInputSubstitution, Sum.elim_inl, Sum.elim_inr, id_eq,
    zero_mul, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun S => input (.query t i) * S i c) hstate

/-- Correctness on the fixed-gate and fixed-key-norm ambient domain. -/
def ComputesAmbientBDROn {n : ℕ} (β η : ℝ)
    (P : Program (AmbientCoordinate h s p extraTokens extraRows extraChannels) n)
    (out : AmbientToken h s extraTokens → AmbientChannel s extraChannels → Fin n) : Prop :=
  ∀ input ∈ AmbientFixedKeyGateDomain β η, P.StandardRegularAt input ∧
    ∀ t c, P.eval input (out t c) = ambientReadoutAt input t c

/-- An ambient circuit restricts to an active circuit with the same gates. -/
theorem computesActiveBDROn_of_computesAmbientBDROn {n : ℕ} (β η : ℝ) (hη : 0 ≤ η) (hs : 0 < s)
    (P : Program (AmbientCoordinate h s p extraTokens extraRows extraChannels) n)
    (out : AmbientToken h s extraTokens → AmbientChannel s extraChannels → Fin n)
    (hcorrect : ComputesAmbientBDROn β η P out) :
    ComputesActiveBDROn β η (P.substituteInputs (ambientInputSubstitution β η hs))
      (fun t c => out (.inl t) (.inl c)) := by
  intro input hi
  have hfull := hcorrect _ (substitutedInput_mem_ambientDomain β η hη hs input hi)
  refine ⟨(P.standardRegularAt_substituteInputs _ input).2 hfull.1, ?_⟩
  intro t c
  rw [Program.eval_substituteInputs]
  exact (hfull.2 (.inl t) (.inl c)).trans (ambientReadoutAt_of_substitutedInput β η hs input t c)

/-- Padding any of the three ambient dimensions preserves the exact
rectangular-exponent gate lower bound. -/
theorem ambientBDR_rectangularExponent_gate_lowerBound {n : ℕ} (β η : ℝ) (hη : 0 ≤ η)
    (P : Program (AmbientCoordinate h s p extraTokens extraRows extraChannels) n)
    (out : AmbientToken h s extraTokens → AmbientChannel s extraChannels → Fin n)
    (hcorrect : ComputesAmbientBDROn β η P out) (hα : β * η ^ 2 ≠ 0)
    (hlambda : 1 - β * η ^ 2 ≠ 0) (hh : 0 < h) (hs : 1 < s)
    {a : ℝ} (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ (p : ℝ)) :
    (h : ℝ) * ((s : ℝ) ^ rectangularRankExponent a - 1) ≤ 2 * (P.nonlinearCount : ℝ) := by
  have hspos : 0 < s := zero_lt_one.trans hs
  have hc := computesActiveBDROn_of_computesAmbientBDROn β η hη hspos P out hcorrect
  simpa only [Program.nonlinearCount_substituteInputs] using
    activeBDR_rectangularExponent_gate_lowerBound β η hη _ _ hc hα hlambda hh hs ha hp

end MatrixComplexity.DeltaRule
