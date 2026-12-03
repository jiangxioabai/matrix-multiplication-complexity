import MatrixComplexityLean.DeltaAmbientRestriction
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn

/-!
# Delta readouts with standard finite indices

The structured restriction uses named active and padding tokens. Its ordered
schedule enumerates every token exactly once. Reindexing by this schedule
and permuting the row and channel coordinates recovers the usual `Fin N`,
`Fin d`, `Fin m` streaming recurrence and preserves circuit costs.
-/

noncomputable section

open scoped BigOperators

namespace MatrixComplexity.DeltaRule

open MatrixComplexity.MatrixProductVerification.AnalyticRank

section Schedule

variable {h s extraTokens : ℕ}

private theorem activeSchedule_eq_completedPrefix (h s : ℕ) :
    activeSchedule h s = activeCompletedPrefix h s h := rfl

private theorem completedPrefix_append {u v : ℕ} (huv : u ≤ v) (hv : v ≤ h) :
    ∃ tail, activeCompletedPrefix h s v = activeCompletedPrefix h s u ++ tail := by
  induction v with
  | zero =>
    have hu : u = 0 := Nat.eq_zero_of_le_zero huv
    subst u
    exact ⟨[], by simp⟩
  | succ v ih =>
    by_cases he : u = v + 1
    · subst u
      exact ⟨[], by simp⟩
    have huv' : u ≤ v := by omega
    have hlt : v < h := hv
    obtain ⟨tail, ht⟩ := ih huv' hlt.le
    refine ⟨tail ++ (List.finRange s).map (.source ⟨v, hlt⟩) ++
      (List.finRange s).map (.readout ⟨v, hlt⟩), ?_⟩
    rw [activeCompletedPrefix_succ hlt, ht]
    simp only [List.append_assoc]

private theorem mappedFinRange_split {α : Type*} (f : Fin s → α) (j : Fin s) :
    let before := ((List.finRange s).take j.val).map f
    let after := ((List.finRange s).drop (j.val + 1)).map f
    (List.finRange s).map f = before ++ f j :: after ∧
      ((List.finRange s).take (j.val + 1)).map f = before ++ [f j] := by
  dsimp only
  have hj : j.val < (List.finRange s).length := by rw [List.length_finRange]; exact j.isLt
  have hget : (List.finRange s)[j.val] = j := by simp
  have hs := (List.take_append_drop j.val (List.finRange s)).symm
  rw [List.drop_eq_getElem_cons hj, hget] at hs
  constructor
  · simpa only [List.map_append, List.map_cons] using congrArg (List.map f) hs
  · simp only [List.take_succ_eq_append_getElem hj, hget, List.map_append,
      List.map_cons, List.map_nil]

private theorem activeSchedule_split (t : RestrictedToken h s) :
    ∃ (before after : List (RestrictedToken h s)),
      activeSchedule h s = before ++ t :: after ∧ activeTokenPrefix t = before ++ [t] := by
  cases t with
  | load j =>
    let f : Fin s → RestrictedToken h s := .load
    obtain ⟨tail, ht⟩ := completedPrefix_append (s := s) (Nat.zero_le h) (le_refl h)
    obtain ⟨hblock, hprefix⟩ := mappedFinRange_split f j
    refine ⟨((List.finRange s).take j.val).map f,
      ((List.finRange s).drop (j.val + 1)).map f ++ tail, ?_, hprefix⟩
    rw [activeSchedule_eq_completedPrefix, ht, activeCompletedPrefix_zero, hblock]
    simp only [List.append_assoc, List.cons_append, f]
  | source u j =>
    let f : Fin s → RestrictedToken h s := .source u
    let g : Fin s → RestrictedToken h s := .readout u
    obtain ⟨tail, ht⟩ := completedPrefix_append (s := s) u.isLt (le_refl h)
    obtain ⟨hblock, hprefix⟩ := mappedFinRange_split f j
    refine ⟨activeCompletedPrefix h s u.val ++ ((List.finRange s).take j.val).map f,
      ((List.finRange s).drop (j.val + 1)).map f ++ (List.finRange s).map g ++ tail, ?_, ?_⟩
    · rw [activeSchedule_eq_completedPrefix, ht, activeCompletedPrefix_succ u.isLt]
      change (activeCompletedPrefix h s u.val ++ (List.finRange s).map f ++ (List.finRange s).map g) ++
        tail = _
      rw [hblock]
      simp only [List.append_assoc, List.cons_append, f]
    · change activeCompletedPrefix h s u.val ++ ((List.finRange s).take (j.val + 1)).map f = _
      simpa only [List.append_assoc, f] using
        congrArg (fun tail => activeCompletedPrefix h s u.val ++ tail) hprefix
  | readout u i =>
    let f : Fin s → RestrictedToken h s := .source u
    let g : Fin s → RestrictedToken h s := .readout u
    obtain ⟨tail, ht⟩ := completedPrefix_append (s := s) u.isLt (le_refl h)
    obtain ⟨hblock, _⟩ := mappedFinRange_split g i
    refine ⟨activeCompletedPrefix h s u.val ++ (List.finRange s).map f ++
        ((List.finRange s).take i.val).map g,
      ((List.finRange s).drop (i.val + 1)).map g ++ tail, ?_, rfl⟩
    rw [activeSchedule_eq_completedPrefix, ht, activeCompletedPrefix_succ u.isLt]
    change (activeCompletedPrefix h s u.val ++ (List.finRange s).map f ++ (List.finRange s).map g) ++
      tail = _
    rw [hblock]
    simp only [List.append_assoc, List.cons_append, g]

/-- The ambient schedule through the designated token, including its update. -/
def ambientTokenPrefix : AmbientToken h s extraTokens → List (AmbientToken h s extraTokens)
  | .inl t => (activeTokenPrefix t).map Sum.inl
  | .inr j => (activeSchedule h s).map Sum.inl ++
      ((List.finRange extraTokens).take (j.val + 1)).map Sum.inr

private theorem ambientSchedule_split (t : AmbientToken h s extraTokens) :
    ∃ (before after : List (AmbientToken h s extraTokens)),
      ambientSchedule h s extraTokens = before ++ t :: after ∧
        ambientTokenPrefix t = before ++ [t] := by
  cases t with
  | inl t =>
    obtain ⟨before, after, hs, hp⟩ := activeSchedule_split t
    refine ⟨before.map Sum.inl, after.map Sum.inl ++ (List.finRange extraTokens).map Sum.inr, ?_, ?_⟩
    · rw [ambientSchedule, hs]
      simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    · rw [ambientTokenPrefix, hp]
      simp only [List.map_append, List.map_cons, List.map_nil]
  | inr j =>
    let f : Fin extraTokens → AmbientToken h s extraTokens := Sum.inr
    obtain ⟨hblock, hprefix⟩ := mappedFinRange_split f j
    refine ⟨(activeSchedule h s).map Sum.inl ++ ((List.finRange extraTokens).take j.val).map f,
      ((List.finRange extraTokens).drop (j.val + 1)).map f, ?_, ?_⟩
    · change (activeSchedule h s).map Sum.inl ++ (List.finRange extraTokens).map f = _
      rw [hblock, List.append_assoc]
    · change (activeSchedule h s).map Sum.inl ++
        ((List.finRange extraTokens).take (j.val + 1)).map f = _
      rw [hprefix, List.append_assoc]

private def tokenShapeEquiv (h s : ℕ) :
    RestrictedToken h s ≃ Fin s ⊕ (Fin h × (Fin s ⊕ Fin s)) where
  toFun
    | .load j => .inl j
    | .source u j => .inr (u, .inl j)
    | .readout u i => .inr (u, .inr i)
  invFun
    | .inl j => .load j
    | .inr (u, .inl j) => .source u j
    | .inr (u, .inr i) => .readout u i
  left_inv t := by cases t <;> rfl
  right_inv t := by rcases t with j | ⟨u, j | i⟩ <;> rfl

local instance (h s : ℕ) : Fintype (RestrictedToken h s) :=
  Fintype.ofEquiv _ (tokenShapeEquiv h s).symm

/-- Every ambient token occurs in the chronological list. -/
theorem mem_ambientSchedule (t : AmbientToken h s extraTokens) : t ∈ ambientSchedule h s extraTokens := by
  obtain ⟨before, after, hs, _⟩ := ambientSchedule_split t
  rw [hs]
  simp

private theorem ambientSchedule_get_bijective :
    Function.Bijective (ambientSchedule h s extraTokens).get := by
  apply (Fintype.bijective_iff_surjective_and_card _).2
  refine ⟨fun t => List.mem_iff_get.mp (mem_ambientSchedule t), ?_⟩
  rw [ambientSchedule_length, Fintype.card_fin]
  have hcard := Fintype.card_congr (tokenShapeEquiv h s)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hcard
  simp only [AmbientToken, Fintype.card_sum, Fintype.card_fin, hcard]
  ring

theorem ambientSchedule_nodup (h s extraTokens : ℕ) : (ambientSchedule h s extraTokens).Nodup :=
  (List.nodup_iff_injective_get).2 ambientSchedule_get_bijective.1

/-- Enumerate the structured time indices in their exact chronological order. -/
def ambientTimeEquiv {N : ℕ} (hN : (ambientSchedule h s extraTokens).length = N) :
    Fin N ≃ AmbientToken h s extraTokens :=
  (finCongr hN.symm).trans (Equiv.ofBijective _ ambientSchedule_get_bijective)

theorem ambientTimeEquiv_apply {N : ℕ} (hN : (ambientSchedule h s extraTokens).length = N) (t : Fin N) :
    ambientTimeEquiv hN t = (ambientSchedule h s extraTokens).get
      ⟨t.val, by simpa only [hN] using t.isLt⟩ := rfl

private theorem ambientSchedule_eq_map_finRange {N : ℕ} (hN : (ambientSchedule h s extraTokens).length = N) :
    (List.finRange N).map (ambientTimeEquiv hN) = ambientSchedule h s extraTokens := by
  apply List.ext_getElem
  · simp [hN]
  · intro i hi hj
    rw [List.getElem_map, List.getElem_finRange, ambientTimeEquiv_apply]
    rfl

/-- Taking the first `t + 1` schedule entries gives the same prefix as the
structured token at position `t`. -/
theorem ambientTokenPrefix_eq_take {N : ℕ} (hN : (ambientSchedule h s extraTokens).length = N) (t : Fin N) :
    ambientTokenPrefix (ambientTimeEquiv hN t) = (ambientSchedule h s extraTokens).take (t.val + 1) := by
  let L := ambientSchedule h s extraTokens
  let a := ambientTimeEquiv hN t
  obtain ⟨before, after, hs, hp⟩ := ambientSchedule_split a
  have hj : before.length < L.length := by
    change before.length < (ambientSchedule h s extraTokens).length
    rw [hs]
    simp
  have hget? : L[before.length]? = some a := by
    change (ambientSchedule h s extraTokens)[before.length]? = some a
    rw [hs, List.getElem?_append_right le_rfl]
    simp
  have hget : L.get ⟨before.length, hj⟩ = a := by
    exact Option.some.inj (by simpa only [List.getElem?_eq_getElem hj, List.get_eq_getElem] using hget?)
  have hi : t.val < L.length := by simpa only [L, hN] using t.isLt
  have hpos : (⟨t.val, hi⟩ : Fin L.length) = ⟨before.length, hj⟩ :=
    ambientSchedule_get_bijective.1 ((ambientTimeEquiv_apply hN t).symm.trans hget.symm)
  have hval : t.val = before.length := congrArg Fin.val hpos
  change ambientTokenPrefix a = (ambientSchedule h s extraTokens).take (t.val + 1)
  rw [hp, hval, hs]
  simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    List.append_assoc, List.singleton_append] using
    (List.take_append_length (l₁ := before ++ [a]) (l₂ := after)).symm

end Schedule

section Recurrence

/-- Standard scalar input coordinates for `N` tokens, `d` rows, and `m` values. -/
inductive FinDeltaCoordinate (N d m : ℕ)
  | key (t : Fin N) (i : Fin d)
  | query (t : Fin N) (i : Fin d)
  | value (t : Fin N) (c : Fin m)
  | gate (t : Fin N)

abbrev FinDeltaState (d m : ℕ) := Fin d → Fin m → ℝ

variable {N d m h s p extraTokens extraRows extraChannels : ℕ}

/-- The ordinary update in standard finite indices. -/
def finDeltaUpdate (input : FinDeltaCoordinate N d m → ℝ) (S : FinDeltaState d m)
    (t : Fin N) : FinDeltaState d m := fun i c =>
  S i c + (input (.gate t) * input (.key t i)) *
    (input (.value t c) - ∑ k, input (.key t k) * S k c)

/-- The state starts at zero and includes the update at the index `t`. -/
def finDeltaStateAt (input : FinDeltaCoordinate N d m → ℝ) (t : Fin N) : FinDeltaState d m :=
  ((List.finRange N).take (t.val + 1)).foldl (finDeltaUpdate input) 0

/-- Each output applies its query to the post-update state. -/
def finDeltaReadoutAt (input : FinDeltaCoordinate N d m → ℝ) (t : Fin N) (c : Fin m) : ℝ :=
  ∑ k, input (.query t k) * finDeltaStateAt input t k c

/-- The domain of equal gates and normalized keys in standard finite indices. -/
def FinDeltaFixedKeyGateDomain (β η : ℝ) : Set (FinDeltaCoordinate N d m → ℝ) :=
  {input | ∀ t, input (.gate t) = β ∧
    ‖(WithLp.toLp 2 (fun i => input (.key t i)) : EuclideanSpace ℝ (Fin d))‖ = η}

/-- A circuit's outputs equal the ordinary recurrence on the prescribed domain. -/
def ComputesFinBDROn {n : ℕ} (β η : ℝ) (P : Program (FinDeltaCoordinate N d m) n)
    (out : Fin N → Fin m → Fin n) : Prop :=
  ∀ input ∈ FinDeltaFixedKeyGateDomain β η, P.StandardRegularAt input ∧
    ∀ t c, P.eval input (out t c) = finDeltaReadoutAt input t c

private def finCoordinateInAmbient (et : Fin N ≃ AmbientToken h s extraTokens)
    (er : Fin d ≃ AmbientRow s p extraRows) (ec : Fin m ≃ AmbientChannel s extraChannels) :
    FinDeltaCoordinate N d m → AmbientCoordinate h s p extraTokens extraRows extraChannels
  | .key t i => .key (et t) (er i)
  | .query t i => .query (et t) (er i)
  | .value t c => .value (et t) (ec c)
  | .gate t => .gate (et t)

private def finInputOfAmbient (et : Fin N ≃ AmbientToken h s extraTokens)
    (er : Fin d ≃ AmbientRow s p extraRows) (ec : Fin m ≃ AmbientChannel s extraChannels)
    (input : AmbientCoordinate h s p extraTokens extraRows extraChannels → ℝ) :
    FinDeltaCoordinate N d m → ℝ := input ∘ finCoordinateInAmbient et er ec

private theorem finInputOfAmbient_mem (et : Fin N ≃ AmbientToken h s extraTokens)
    (er : Fin d ≃ AmbientRow s p extraRows) (ec : Fin m ≃ AmbientChannel s extraChannels)
    {β η : ℝ} (hη : 0 ≤ η) (input : AmbientCoordinate h s p extraTokens extraRows extraChannels → ℝ)
    (hi : input ∈ AmbientFixedKeyGateDomain β η) :
    finInputOfAmbient et er ec input ∈ FinDeltaFixedKeyGateDomain β η := by
  intro t
  refine ⟨(hi (et t)).1, ?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) hη).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  have hn := congrArg (fun x : ℝ => x ^ 2) (hi (et t)).2
  rw [EuclideanSpace.real_norm_sq_eq] at hn
  change (∑ k, (input (.key (et t) (er k))) ^ 2) = η ^ 2
  exact (er.sum_comp (fun k => input (.key (et t) k) ^ 2)).trans hn

private def pullbackState (er : Fin d ≃ AmbientRow s p extraRows)
    (ec : Fin m ≃ AmbientChannel s extraChannels) (S : AmbientState s p extraRows extraChannels) :
    FinDeltaState d m := fun i c => S (er i) (ec c)

private theorem finDeltaUpdate_rename (et : Fin N ≃ AmbientToken h s extraTokens)
    (er : Fin d ≃ AmbientRow s p extraRows) (ec : Fin m ≃ AmbientChannel s extraChannels)
    (input : AmbientCoordinate h s p extraTokens extraRows extraChannels → ℝ)
    (S : AmbientState s p extraRows extraChannels) (t : Fin N) :
    finDeltaUpdate (finInputOfAmbient et er ec input) (pullbackState er ec S) t =
      pullbackState er ec (ambientUpdate input S (et t)) := by
  funext i c
  change S (er i) (ec c) + (input (.gate (et t)) * input (.key (et t) (er i))) *
    (input (.value (et t) (ec c)) - ∑ k, input (.key (et t) (er k)) * S (er k) (ec c)) =
      S (er i) (ec c) + (input (.gate (et t)) * input (.key (et t) (er i))) *
        (input (.value (et t) (ec c)) - ∑ k, input (.key (et t) k) * S k (ec c))
  rw [er.sum_comp (fun k => input (.key (et t) k) * S k (ec c))]

private theorem finDeltaFold_rename (et : Fin N ≃ AmbientToken h s extraTokens)
    (er : Fin d ≃ AmbientRow s p extraRows) (ec : Fin m ≃ AmbientChannel s extraChannels)
    (input : AmbientCoordinate h s p extraTokens extraRows extraChannels → ℝ)
    (S : AmbientState s p extraRows extraChannels) (ts : List (Fin N)) :
    ts.foldl (finDeltaUpdate (finInputOfAmbient et er ec input)) (pullbackState er ec S) =
      pullbackState er ec ((ts.map et).foldl (ambientUpdate input) S) := by
  induction ts generalizing S with
  | nil => rfl
  | cons t ts ih => simp only [List.foldl_cons, List.map_cons, finDeltaUpdate_rename, ih]

private theorem ambientStateAt_eq_foldl_prefix
    (input : AmbientCoordinate h s p extraTokens extraRows extraChannels → ℝ)
    (t : AmbientToken h s extraTokens) :
    ambientStateAt input t = (ambientTokenPrefix t).foldl (ambientUpdate input) 0 := by
  cases t <;> simp only [ambientStateAt, ambientTokenPrefix, List.foldl_map, List.foldl_append]

private theorem finDeltaStateAt_rename (hN : (ambientSchedule h s extraTokens).length = N)
    (er : Fin d ≃ AmbientRow s p extraRows) (ec : Fin m ≃ AmbientChannel s extraChannels)
    (input : AmbientCoordinate h s p extraTokens extraRows extraChannels → ℝ) (t : Fin N) :
    finDeltaStateAt (finInputOfAmbient (ambientTimeEquiv hN) er ec input) t =
      pullbackState er ec (ambientStateAt input (ambientTimeEquiv hN t)) := by
  rw [finDeltaStateAt, ambientStateAt_eq_foldl_prefix, ambientTokenPrefix_eq_take hN t]
  change ((List.finRange N).take (t.val + 1)).foldl
      (finDeltaUpdate (finInputOfAmbient (ambientTimeEquiv hN) er ec input)) (pullbackState er ec 0) = _
  rw [finDeltaFold_rename, List.map_take, ambientSchedule_eq_map_finRange hN]

private theorem finDeltaReadoutAt_rename (hN : (ambientSchedule h s extraTokens).length = N)
    (er : Fin d ≃ AmbientRow s p extraRows) (ec : Fin m ≃ AmbientChannel s extraChannels)
    (input : AmbientCoordinate h s p extraTokens extraRows extraChannels → ℝ) (t : Fin N) (c : Fin m) :
    finDeltaReadoutAt (finInputOfAmbient (ambientTimeEquiv hN) er ec input) t c =
      ambientReadoutAt input (ambientTimeEquiv hN t) (ec c) := by
  unfold finDeltaReadoutAt ambientReadoutAt
  rw [finDeltaStateAt_rename]
  exact er.sum_comp (fun k => input (.query (ambientTimeEquiv hN t) k) *
    ambientStateAt input (ambientTimeEquiv hN t) k (ec c))

private def ambientRowEquiv (hd : Fintype.card (AmbientRow s p extraRows) = d) :
    Fin d ≃ AmbientRow s p extraRows :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hd.symm)

private def ambientChannelEquiv (hm : Fintype.card (AmbientChannel s extraChannels) = m) :
    Fin m ≃ AmbientChannel s extraChannels :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hm.symm)

/-- Reinterpret the canonical program's input instructions in the ambient indices. -/
def canonicalProgramInAmbient {n : ℕ} (hN : (ambientSchedule h s extraTokens).length = N)
    (hd : Fintype.card (AmbientRow s p extraRows) = d)
    (hm : Fintype.card (AmbientChannel s extraChannels) = m) (P : Program (FinDeltaCoordinate N d m) n) :
    Program (AmbientCoordinate h s p extraTokens extraRows extraChannels) n :=
  P.substituteInputs (fun x => .inr
    (finCoordinateInAmbient (ambientTimeEquiv hN) (ambientRowEquiv hd) (ambientChannelEquiv hm) x))

/-- Choose the original circuit's output registers for the ambient indices. -/
def canonicalOutputsInAmbient {n : ℕ} (hN : (ambientSchedule h s extraTokens).length = N)
    (hm : Fintype.card (AmbientChannel s extraChannels) = m) (out : Fin N → Fin m → Fin n) :
    AmbientToken h s extraTokens → AmbientChannel s extraChannels → Fin n :=
  fun t c => out ((ambientTimeEquiv hN).symm t) ((ambientChannelEquiv hm).symm c)

@[simp] theorem canonicalProgramInAmbient_nonlinearCount {n : ℕ}
    (hN : (ambientSchedule h s extraTokens).length = N) (hd : Fintype.card (AmbientRow s p extraRows) = d)
    (hm : Fintype.card (AmbientChannel s extraChannels) = m) (P : Program (FinDeltaCoordinate N d m) n) :
    (canonicalProgramInAmbient hN hd hm P).nonlinearCount = P.nonlinearCount :=
  Program.nonlinearCount_substituteInputs P _

/-- Correctness in standard indices implies correctness in the structured
ambient indices for the same norm promise and arithmetic gate model. -/
theorem computesAmbientBDROn_of_computesFinBDROn {n : ℕ} (β η : ℝ) (hη : 0 ≤ η)
    (hN : (ambientSchedule h s extraTokens).length = N)
    (hd : Fintype.card (AmbientRow s p extraRows) = d)
    (hm : Fintype.card (AmbientChannel s extraChannels) = m)
    (P : Program (FinDeltaCoordinate N d m) n) (out : Fin N → Fin m → Fin n)
    (hP : ComputesFinBDROn β η P out) :
    ComputesAmbientBDROn β η (canonicalProgramInAmbient hN hd hm P)
      (canonicalOutputsInAmbient hN hm out) := by
  intro input hi
  let et := ambientTimeEquiv hN
  let er := ambientRowEquiv hd
  let ec := ambientChannelEquiv hm
  have hf := hP _ (finInputOfAmbient_mem et er ec hη input hi)
  refine ⟨(P.standardRegularAt_substituteInputs _ input).2 hf.1, ?_⟩
  intro t c
  rw [canonicalProgramInAmbient, Program.eval_substituteInputs]
  exact (hf.2 (et.symm t) (ec.symm c)).trans (by
    simpa only [et, Equiv.apply_symm_apply] using
      finDeltaReadoutAt_rename hN er ec input (et.symm t) (ec.symm c))

/-- The finite gate lower bound in the usual `Fin N`, `Fin d`, `Fin m` indices. -/
theorem finBDR_rectangularExponent_gate_lowerBound {n : ℕ} (β η : ℝ) (hη : 0 ≤ η)
    (P : Program (FinDeltaCoordinate N d m) n) (out : Fin N → Fin m → Fin n)
    (hP : ComputesFinBDROn β η P out) (hα : β * η ^ 2 ≠ 0)
    (hlambda : 1 - β * η ^ 2 ≠ 0) (hh : 0 < h) (hs : 1 < s)
    (ht : s * (2 * h + 1) ≤ N) (hr : 2 * s + p ≤ d) (hc : s ≤ m)
    {a : ℝ} (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ (p : ℝ)) :
    (h : ℝ) * ((s : ℝ) ^ rectangularRankExponent a - 1) ≤ 2 * (P.nonlinearCount : ℝ) := by
  let et := N - s * (2 * h + 1)
  let er := d - (2 * s + p)
  let ec := m - s
  have hN : (ambientSchedule h s et).length = N := by
    rw [ambientSchedule_length]
    exact Nat.add_sub_of_le ht
  have hd : Fintype.card (AmbientRow s p er) = d := by
    rw [ambientRow_card]
    exact Nat.add_sub_of_le hr
  have hm : Fintype.card (AmbientChannel s ec) = m := by
    rw [ambientChannel_card]
    exact Nat.add_sub_of_le hc
  have hcorrect := computesAmbientBDROn_of_computesFinBDROn β η hη hN hd hm P out hP
  simpa only [canonicalProgramInAmbient_nonlinearCount] using
    ambientBDR_rectangularExponent_gate_lowerBound β η hη _ _ hcorrect hα hlambda hh hs ha hp

end Recurrence

end MatrixComplexity.DeltaRule
