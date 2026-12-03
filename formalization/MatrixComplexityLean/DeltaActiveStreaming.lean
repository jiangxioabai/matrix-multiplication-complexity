import MatrixComplexityLean.DeltaProgramReadouts

/-!
# The active restriction in the original streaming recurrence

Start at the zero state, run the one-hot loads, and evaluate each readout
at its own token. Correctness on the fixed-gate, fixed-norm domain gives
correctness on the normalized perturbation curves.
-/

noncomputable section

open scoped BigOperators

namespace MatrixComplexity.DeltaRule

open MatrixComplexity.MatrixProductVerification.AnalyticRank

variable {h s p : ℕ}

/-- An actual Delta update, with the residual value computed before the write. -/
def activeUpdate (input : RestrictedCoordinate h s p → ℝ) (S : RowArray ℝ s p)
    (t : RestrictedToken h s) : RowArray ℝ s p := fun i c =>
  S i c + (input (.gate t) * input (.key t i)) *
    (input (.value t c) - ∑ k, input (.key t k) * S k c)

private def activeLoadedState (input : RestrictedCoordinate h s p → ℝ) : RowArray ℝ s p :=
  (List.finRange s).foldl (fun S j => activeUpdate input S (.load j)) 0

private def activeRounds (input : RestrictedCoordinate h s p → ℝ) : ℕ → RowArray ℝ s p
  | 0 => activeLoadedState input
  | u + 1 => if hu : u < h then
      let u' : Fin h := ⟨u, hu⟩
      let S := (List.finRange s).foldl (fun S j => activeUpdate input S (.source u' j))
        (activeRounds input u)
      (List.finRange s).foldl (fun S i => activeUpdate input S (.readout u' i)) S
    else activeRounds input u

/-- The full active state just after the designated token. -/
def activeStateAt (input : RestrictedCoordinate h s p → ℝ) :
    RestrictedToken h s → RowArray ℝ s p
  | .load j => ((List.finRange s).take (j.val + 1)).foldl
      (fun S i => activeUpdate input S (.load i)) 0
  | .source u j => ((List.finRange s).take (j.val + 1)).foldl
      (fun S i => activeUpdate input S (.source u i)) (activeRounds input u.val)
  | .readout u i =>
      let S := (List.finRange s).foldl (fun S j => activeUpdate input S (.source u j))
        (activeRounds input u.val)
      let S := ((List.finRange s).take i.val).foldl
        (fun S j => activeUpdate input S (.readout u j)) S
      activeUpdate input S (.readout u i)

/-- The query applied to the state just after the same token's update. -/
def activeReadoutAt (input : RestrictedCoordinate h s p → ℝ) (t : RestrictedToken h s)
    (c : Fin s) : ℝ :=
  ∑ k, input (.query t k) * activeStateAt input t k c

private def prefixRounds (h s : ℕ) : ℕ → List (RestrictedToken h s)
  | 0 => (List.finRange s).map .load
  | u + 1 => if hu : u < h then
      prefixRounds h s u ++ (List.finRange s).map (.source ⟨u, hu⟩) ++
        (List.finRange s).map (.readout ⟨u, hu⟩)
    else prefixRounds h s u

/-- The chronological list of the active loads, source steps, and readouts. -/
def activeSchedule (h s : ℕ) : List (RestrictedToken h s) := prefixRounds h s h

private theorem prefixRounds_length {h s u : ℕ} (hu : u ≤ h) :
    (prefixRounds h s u).length = s * (2 * u + 1) := by
  induction u with
  | zero => simp [prefixRounds]
  | succ u ih =>
    have hu' : u < h := hu
    simp only [prefixRounds, dite_eq_left hu', List.length_append, List.length_map,
      List.length_finRange, ih hu'.le]
    ring

/-- The exact active time budget counts one load and two tokens per round for each row. -/
theorem activeSchedule_length (h s : ℕ) : (activeSchedule h s).length = s * (2 * h + 1) :=
  prefixRounds_length le_rfl

/-- The active schedule through `u` completed rounds, including the loads. -/
def activeCompletedPrefix (h s u : ℕ) : List (RestrictedToken h s) := prefixRounds h s u

theorem activeCompletedPrefix_zero (h s : ℕ) :
    activeCompletedPrefix h s 0 = (List.finRange s).map .load := by
  simp [activeCompletedPrefix, prefixRounds]

theorem activeCompletedPrefix_succ {h s u : ℕ} (hu : u < h) :
    activeCompletedPrefix h s (u + 1) = activeCompletedPrefix h s u ++
      (List.finRange s).map (.source ⟨u, hu⟩) ++ (List.finRange s).map (.readout ⟨u, hu⟩) := by
  unfold activeCompletedPrefix
  rw [prefixRounds, dite_eq_left hu]

/-- The active stream prefix through the indicated token, including its update. -/
def activeTokenPrefix : RestrictedToken h s → List (RestrictedToken h s)
  | .load j => ((List.finRange s).take (j.val + 1)).map .load
  | .source u j => prefixRounds h s u.val ++
      ((List.finRange s).take (j.val + 1)).map (.source u)
  | .readout u i => prefixRounds h s u.val ++ (List.finRange s).map (.source u) ++
      ((List.finRange s).take i.val).map (.readout u) ++ [.readout u i]

private theorem activeRounds_eq_foldl (input : RestrictedCoordinate h s p → ℝ) (u : ℕ) :
    activeRounds input u = (prefixRounds h s u).foldl (activeUpdate input) 0 := by
  induction u with
  | zero => simp [activeRounds, prefixRounds, activeLoadedState, List.foldl_map]
  | succ u ih =>
    by_cases hu : u < h <;>
      simp [activeRounds, prefixRounds, hu, List.foldl_append, List.foldl_map, ih]

/-- The update state equals a fold over the ordinary finite stream prefix. -/
theorem activeStateAt_eq_foldl (input : RestrictedCoordinate h s p → ℝ) (t : RestrictedToken h s) :
    activeStateAt input t = (activeTokenPrefix t).foldl (activeUpdate input) 0 := by
  cases t <;> simp only [activeStateAt, activeTokenPrefix, List.foldl_append, List.foldl_map,
    List.foldl_cons, List.foldl_nil, activeRounds_eq_foldl]

private def partialLoad (g : ℝ) (done : Finset (Fin s)) : RowArray ℝ s p :=
  fun i c => if i = Sum.inl c ∧ c ∈ done then g else 0

private theorem loadStep_partial (β η : ℝ) (A : QueryBatch h s p) (B : AuxBatch h s p)
    (x y : ℝ) (done : Finset (Fin s)) (j : Fin s) (hj : j ∉ done) :
    activeUpdate (restrictedInput β η A B x y) (partialLoad (β * η) done) (.load j) =
      partialLoad (β * η) (insert j done) := by
  funext i c
  have hrow : partialLoad (s := s) (p := p) (β * η) done (Sum.inl j) c = 0 := by
    by_cases hc : j = c
    · subst c
      simp [partialLoad, hj]
    · simp [partialLoad, hc]
  have hsum : (∑ k : RestrictionRow s p, η * coordinateVector (Sum.inl j) k *
      partialLoad (β * η) done k c) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = Sum.inl j
    · subst k
      simp [hrow]
    · simp [coordinateVector, hk]
  change partialLoad (β * η) done i c + (β * (η * coordinateVector (Sum.inl j) i)) *
    (coordinateVector j c - ∑ k : RestrictionRow s p,
      η * coordinateVector (Sum.inl j) k * partialLoad (β * η) done k c) = _
  rw [hsum]
  by_cases hi : i = Sum.inl j <;> by_cases hc : c = j
  · subst i
    subst c
    simp [partialLoad, hj, coordinateVector]
  · subst i
    simp [partialLoad, hc, Ne.symm hc, coordinateVector]
  · subst c
    simp [partialLoad, hi, coordinateVector]
  · simp [partialLoad, hi, hc, coordinateVector]

private theorem fold_loadSteps (β η : ℝ) (A : QueryBatch h s p) (B : AuxBatch h s p) (x y : ℝ)
    (is : List (Fin s)) (hn : is.Nodup) (done : Finset (Fin s))
    (hd : ∀ j ∈ is, j ∉ done) :
    is.foldl (fun S j => activeUpdate (restrictedInput β η A B x y) S (.load j))
      (partialLoad (β * η) done) = partialLoad (β * η) (done ∪ is.toFinset) := by
  induction is generalizing done with
  | nil => simp
  | cons j is ih =>
    rw [List.foldl_cons, loadStep_partial β η A B x y done j (hd j (by simp))]
    rw [ih (List.nodup_cons.mp hn).2 _ (by
      intro k hk hm
      rcases Finset.mem_insert.mp hm with rfl | hk'
      · exact (List.nodup_cons.mp hn).1 hk
      · exact hd k (List.mem_cons_of_mem j hk) hk')]
    congr 1
    ext k
    simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert, or_assoc, or_left_comm]

private theorem loadedState_eq (β η : ℝ) (A : QueryBatch h s p) (B : AuxBatch h s p) (x y : ℝ) :
    activeLoadedState (restrictedInput β η A B x y) =
      (roundState (s := s) (p := p) (β * η) 0 0).constant := by
  have hzero : partialLoad (s := s) (p := p) (β * η) ∅ = 0 := by
    funext i c
    simp [partialLoad]
  unfold activeLoadedState
  rw [← hzero, fold_loadSteps β η A B x y _ (List.nodup_finRange s) _ (by simp)]
  funext i c
  cases i with
  | inl j =>
    change (if Sum.inl j = (Sum.inl c : RestrictionRow s p) ∧
      c ∈ (∅ : Finset (Fin s)) ∪ (List.finRange s).toFinset then β * η else 0) =
        if j = c then β * η else 0
    simp [List.toFinset_finRange]
  | inr j =>
    change (if Sum.inr j = (Sum.inl c : RestrictionRow s p) ∧
      c ∈ (∅ : Finset (Fin s)) ∪ (List.finRange s).toFinset then β * η else 0) = 0
    simp

private theorem activeUpdate_zeroValue (input : RestrictedCoordinate h s p → ℝ)
    (S : RowArray ℝ s p) (t : RestrictedToken h s) (hv : ∀ c, input (.value t c) = 0) (i : RestrictionRow s p)
    (c : Fin s) :
    activeUpdate input S t i c = ∑ k, ((if i = k then 1 else 0) -
      input (.gate t) * (input (.key t i) * input (.key t k))) * S k c := by
  have hd : (∑ k, (if i = k then 1 else 0) * S k c) = S i c := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  simp only [activeUpdate, hv, zero_sub, mul_neg, ← sub_eq_add_neg, sub_mul,
    Finset.sum_sub_distrib, hd, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem activeSource_eq (β η : ℝ) (A : QueryBatch h s p) (B : AuxBatch h s p)
    (x y : ℝ) (F : AnalyticState s p) (u : Fin h) (j : Fin s) :
    activeUpdate (restrictedInput β η A B x y) (F x y) (.source u j) =
      analyticSourceStep β η (B u) F j x y := by
  funext i c
  rw [activeUpdate_zeroValue _ _ _ (by intro c; rfl)]
  rfl

private theorem activeReadoutUpdate_eq (β η : ℝ) (A : QueryBatch h s p) (B : AuxBatch h s p)
    (x y : ℝ) (F : AnalyticState s p) (u : Fin h) (i : Fin s) :
    activeUpdate (restrictedInput β η A B x y) (F x y) (.readout u i) =
      analyticReadoutStep β η (A u) F i x y := by
  funext k c
  rw [activeUpdate_zeroValue _ _ _ (by intro c; rfl)]
  rfl

private theorem fold_evaluate (f : RowArray ℝ s p → Fin s → RowArray ℝ s p)
    (g : AnalyticState s p → Fin s → AnalyticState s p) (x y : ℝ)
    (he : ∀ F i, f (F x y) i = g F i x y) (is : List (Fin s)) (F : AnalyticState s p) :
    is.foldl f (F x y) = is.foldl g F x y := by
  induction is generalizing F with
  | nil => rfl
  | cons i is ih => simpa only [List.foldl_cons, he] using ih (g F i)

private theorem activeRounds_eq (β η : ℝ) (A : QueryBatch h s p) (B : AuxBatch h s p)
    (x y : ℝ) (u : ℕ) (hu : u ≤ h) :
    activeRounds (restrictedInput β η A B x y) u =
      runAnalyticRestriction β η (extendRounds A) (extendRounds B) u x y := by
  induction u with
  | zero => exact loadedState_eq β η A B x y
  | succ u ih =>
    have hu' : u < h := hu
    let round : Fin h := ⟨u, hu'⟩
    let F := runAnalyticRestriction β η (extendRounds A) (extendRounds B) u
    rw [activeRounds, dite_eq_left hu', ih hu'.le, runAnalyticRestriction,
      extendRounds_apply_lt _ _ hu', extendRounds_apply_lt _ _ hu']
    change (List.finRange s).foldl
        (fun S i => activeUpdate (restrictedInput β η A B x y) S (.readout round i))
        ((List.finRange s).foldl
          (fun S j => activeUpdate (restrictedInput β η A B x y) S (.source round j)) (F x y)) =
      analyticReadoutRound β η (A round) (analyticSourceRound β η (B round) F) x y
    have hs := fold_evaluate (fun S j => activeUpdate (restrictedInput β η A B x y) S (.source round j))
      (analyticSourceStep β η (B round)) x y (fun S j => activeSource_eq β η A B x y S round j)
      (List.finRange s) F
    rw [hs]
    exact fold_evaluate (fun S i => activeUpdate (restrictedInput β η A B x y) S (.readout round i))
      (analyticReadoutStep β η (A round)) x y (fun S i => activeReadoutUpdate_eq β η A B x y S round i)
      (List.finRange s) (analyticSourceRound β η (B round) F)

/-- At each selected token the ordinary streaming recurrence gives the
normalized analytical readout used to extract matrix products. -/
theorem activeReadoutAt_restrictedInput (β η : ℝ) (A : QueryBatch h s p) (B : AuxBatch h s p)
    (x y : ℝ) (u : Fin h) (i c : Fin s) :
    activeReadoutAt (restrictedInput β η A B x y) (.readout u i) c =
      analyticReadoutInOrder β η (extendRounds A) (extendRounds B) u.val i c x y := by
  unfold activeReadoutAt
  change (∑ k, coordinateVector (readoutRow i) k *
    activeStateAt (restrictedInput β η A B x y) (.readout u i) k c) = _
  rw [Finset.sum_eq_single (readoutRow i)]
  · have hunit : coordinateVector (readoutRow (p := p) i) (readoutRow i) = 1 := by
      simp [coordinateVector]
    rw [hunit, one_mul]
    let F := runAnalyticRestriction β η (extendRounds A) (extendRounds B) u.val
    rw [activeStateAt, activeRounds_eq β η A B x y _ u.isLt.le]
    have hsource := fold_evaluate (fun S j => activeUpdate (restrictedInput β η A B x y) S (.source u j))
      (analyticSourceStep β η (B u)) x y (fun S j => activeSource_eq β η A B x y S u j)
      (List.finRange s) F
    rw [hsource]
    let G := analyticSourceRound β η (B u) F
    have hread := fold_evaluate (fun S j => activeUpdate (restrictedInput β η A B x y) S (.readout u j))
      (analyticReadoutStep β η (A u)) x y (fun S j => activeReadoutUpdate_eq β η A B x y S u j)
      ((List.finRange s).take i.val) G
    change activeUpdate (restrictedInput β η A B x y)
      (((List.finRange s).take i.val).foldl
        (fun S j => activeUpdate (restrictedInput β η A B x y) S (.readout u j)) (G x y))
      (.readout u i) (readoutRow i) c = _
    rw [hread]
    let H := ((List.finRange s).take i.val).foldl (analyticReadoutStep β η (A u)) G
    change activeUpdate (restrictedInput β η A B x y) (H x y) (.readout u i) (readoutRow i) c = _
    rw [activeReadoutUpdate_eq β η A B x y H u i, analyticReadoutInOrder, analyticReadout,
      extendRounds_apply_lt _ _ u.isLt, extendRounds_apply_lt _ _ u.isLt] <;> rfl
  · intro k _ hk
    simp [coordinateVector, hk]
  · simp

/-- Standard-domain correctness for the active streaming problem. -/
def ComputesActiveBDROn {n : ℕ} (β η : ℝ) (P : Program (RestrictedCoordinate h s p) n)
    (out : RestrictedToken h s → Fin s → Fin n) : Prop :=
  ∀ input ∈ FixedKeyGateDomain β η, P.StandardRegularAt input ∧
    ∀ t c, P.eval input (out t c) = activeReadoutAt input t c

/-- Domain correctness supplies both regularity at the base and the exact
ordered-readout identities needed by the shared arithmetic product bound. -/
theorem computesActiveBDROn_satisfies_restriction {n : ℕ} (β η : ℝ) (hη : 0 ≤ η)
    (P : Program (RestrictedCoordinate h s p) n) (out : RestrictedToken h s → Fin s → Fin n)
    (hc : ComputesActiveBDROn β η P out) :
    P.StandardRegularAt (restrictedInputBase β η) ∧
      SolvesRestrictedReadouts β η P (fun o => out (.readout o.1 o.2.1) o.2.2) := by
  refine ⟨(hc _ (restrictedInputBase_mem_fixedKeyGateDomain β η hη)).1, ?_⟩
  intro A B o x y
  have hi := restrictedInput_mem_fixedKeyGateDomain β η hη A B x y
  exact ((hc _ hi).2 (.readout o.1 o.2.1) o.2.2).trans
    (activeReadoutAt_restrictedInput β η A B x y o.1 o.2.1 o.2.2)

end MatrixComplexity.DeltaRule
