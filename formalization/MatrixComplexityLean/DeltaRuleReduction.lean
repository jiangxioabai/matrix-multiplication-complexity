import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Independent products in batched delta-rule readouts

The three row blocks in the lower-bound restriction are source, auxiliary,
and readout. This file works with the four coefficients of the state modulo
`(x²,y²)`. It follows the source and readout steps of Section 5.2 of
*The Arithmetic Complexity of Batched Delta-Rule Readouts*.
-/

namespace MatrixComplexity.DeltaRule

open scoped BigOperators

universe u

variable {K : Type u} [CommRing K] {s p : ℕ}

/-- Rows in the active restriction, in the order source, auxiliary, readout. -/
abbrev RestrictionRow (s p : ℕ) := Fin s ⊕ (Fin p ⊕ Fin s)

private abbrev source (j : Fin s) : RestrictionRow s p := .inl j

/-- A row that is addressed by a readout query. -/
abbrev readoutRow (j : Fin s) : RestrictionRow s p := .inr (.inr j)

abbrev RowArray (K : Type u) (s p : ℕ) := RestrictionRow s p → Fin s → K
abbrev AuxMatrix (K : Type u) (s p : ℕ) := Matrix (Fin p) (Fin s) K
abbrev ReadMatrix (K : Type u) (s : ℕ) := Matrix (Fin s) (Fin s) K
abbrev QueryMatrix (K : Type u) (s p : ℕ) := Matrix (Fin s) (Fin p) K

/-- Coefficients of `1`, `x`, `y`, and `xy` in the restricted state. -/
structure RestrictionState (K : Type u) (s p : ℕ) where
  constant : RowArray K s p
  x : RowArray K s p
  y : RowArray K s p
  mixed : RowArray K s p

omit [CommRing K] in
private theorem state_ext {S T : RestrictionState K s p}
    (h₀ : S.constant = T.constant) (hx : S.x = T.x) (hy : S.y = T.y)
    (hm : S.mixed = T.mixed) : S = T := by
  cases S
  cases T
  cases h₀
  cases hx
  cases hy
  cases hm
  rfl

/-- Zeroth-order action of a step with base key along row `r`. -/
def diagonalAction (α : K) (r : RestrictionRow s p) (M : RowArray K s p) :
    RowArray K s p :=
  fun i c => (if i = r then 1 - α else 1) * M i c

/-- Coefficient of the key parameter in the action of
`I - α (eᵣ + z w)(eᵣ + z w)ᵀ` modulo `z²`. -/
def perturbationAction (α : K) (r : RestrictionRow s p) (w : RestrictionRow s p → K)
    (M : RowArray K s p) : RowArray K s p :=
  fun i c => -α * ((if i = r then ∑ k, w k * M k c else 0) + w i * M r c)

/-- Auxiliary coordinates of a source column or readout row. -/
def onAux (v : Fin p → K) : RestrictionRow s p → K
  | .inl _ => 0
  | .inr (.inl k) => v k
  | .inr (.inr _) => 0

/-- A source key varies in the `y` parameter. -/
def sourceStep (α : K) (B : AuxMatrix K s p) (S : RestrictionState K s p)
    (j : Fin s) : RestrictionState K s p :=
  let r := source j
  let w := onAux (fun k => B k j)
  ⟨diagonalAction α r S.constant, diagonalAction α r S.x,
    diagonalAction α r S.y + perturbationAction α r w S.constant,
    diagonalAction α r S.mixed + perturbationAction α r w S.x⟩

/-- A readout key varies in the `x` parameter. -/
def readoutStep (α : K) (A : QueryMatrix K s p) (S : RestrictionState K s p)
    (i : Fin s) : RestrictionState K s p :=
  let r := readoutRow i
  let w := onAux (A i)
  ⟨diagonalAction α r S.constant,
    diagonalAction α r S.x + perturbationAction α r w S.constant,
    diagonalAction α r S.y,
    diagonalAction α r S.mixed + perturbationAction α r w S.y⟩

private def sourceRows (diag : Fin s → K) : RowArray K s p
  | .inl j, c => if j = c then diag j else 0
  | .inr _, _ => 0

private def auxiliaryRows (H : AuxMatrix K s p) : RowArray K s p
  | .inr (.inl k), c => H k c
  | _, _ => 0

private def readoutRows (T : ReadMatrix K s) : RowArray K s p
  | .inr (.inr i), c => T i c
  | _, _ => 0

/-- The invariant before any round, and after a complete round. -/
def roundState (scale : K) (H : AuxMatrix K s p) (T : ReadMatrix K s) :
    RestrictionState K s p :=
  ⟨sourceRows (fun _ => scale), 0, auxiliaryRows H, readoutRows T⟩

/-- Auxiliary block after the source steps, with its preceding source scale. -/
def nextAux (α scale : K) (H B : AuxMatrix K s p) : AuxMatrix K s p :=
  fun k c => H k c - α * scale * B k c

/-- Mixed block after the readout steps. -/
def nextMixed (α : K) (A : QueryMatrix K s p) (H : AuxMatrix K s p)
    (T : ReadMatrix K s) : ReadMatrix K s :=
  fun i c => (1 - α) * T i c - α * (A * H) i c

private def sourcePartial (α scale : K) (H B : AuxMatrix K s p) (T : ReadMatrix K s)
    (done : Finset (Fin s)) : RestrictionState K s p :=
  ⟨sourceRows (fun j => if j ∈ done then (1 - α) * scale else scale), 0,
    auxiliaryRows (fun k c => if c ∈ done then nextAux α scale H B k c else H k c),
    readoutRows T⟩

private def readoutPartial (α scale : K) (A : QueryMatrix K s p) (H : AuxMatrix K s p)
    (T : ReadMatrix K s) (done : Finset (Fin s)) : RestrictionState K s p :=
  ⟨sourceRows (fun _ => scale), 0, auxiliaryRows H,
    readoutRows (fun i c => if i ∈ done then nextMixed α A H T i c else T i c)⟩

private theorem sourceStep_partial (α scale : K) (H B : AuxMatrix K s p)
    (T : ReadMatrix K s) (done : Finset (Fin s)) (j : Fin s) (hj : j ∉ done) :
    sourceStep α B (sourcePartial α scale H B T done) j =
      sourcePartial α scale H B T (insert j done) := by
  apply state_ext
  · funext i c
    rcases i with i | (i | i)
    · by_cases hij : i = j
      · subst i
        by_cases hjc : j = c
        · subst c
          simp [sourceStep, sourcePartial, diagonalAction, sourceRows, hj]
        · simp [sourceStep, sourcePartial, diagonalAction, sourceRows, hjc]
      · simp [sourceStep, sourcePartial, diagonalAction, sourceRows, hij]
    · simp [sourceStep, sourcePartial, diagonalAction, sourceRows]
    · simp [sourceStep, sourcePartial, diagonalAction, sourceRows]
  · funext i c
    simp [sourceStep, sourcePartial, diagonalAction]
  · funext i c
    rcases i with i | (i | i)
    · simp [sourceStep, sourcePartial, diagonalAction, perturbationAction, onAux,
        auxiliaryRows, sourceRows]
    · by_cases hc : c = j
      · subst c
        simp [sourceStep, sourcePartial, diagonalAction, perturbationAction, onAux,
          auxiliaryRows, sourceRows, nextAux, hj]
        ring
      · simp [sourceStep, sourcePartial, diagonalAction, perturbationAction, onAux,
          auxiliaryRows, sourceRows, Ne.symm hc, hc]
    · simp [sourceStep, sourcePartial, diagonalAction, perturbationAction, onAux, auxiliaryRows]
  · funext i c
    rcases i with i | (i | i) <;>
      simp [sourceStep, sourcePartial, diagonalAction, perturbationAction, readoutRows]

private theorem readoutStep_partial (α scale : K) (A : QueryMatrix K s p) (H : AuxMatrix K s p)
    (T : ReadMatrix K s) (done : Finset (Fin s)) (i : Fin s) (hi : i ∉ done) :
    readoutStep α A (readoutPartial α scale A H T done) i =
      readoutPartial α scale A H T (insert i done) := by
  apply state_ext
  · funext k c
    rcases k with k | (k | k) <;> simp [readoutStep, readoutPartial, diagonalAction, sourceRows]
  · funext k c
    simp [readoutStep, readoutPartial, diagonalAction, perturbationAction, sourceRows, onAux]
  · funext k c
    rcases k with k | (k | k) <;>
      simp [readoutStep, readoutPartial, diagonalAction, auxiliaryRows]
  · funext k c
    rcases k with k | (k | k)
    · simp [readoutStep, readoutPartial, diagonalAction, perturbationAction, onAux,
        auxiliaryRows, readoutRows]
    · simp [readoutStep, readoutPartial, diagonalAction, perturbationAction, onAux,
        auxiliaryRows, readoutRows]
    · by_cases hki : k = i
      · subst k
        simp [readoutStep, readoutPartial, diagonalAction, perturbationAction, onAux,
          auxiliaryRows, readoutRows, nextMixed, Matrix.mul_apply, hi,
          sub_eq_add_neg]
      · simp [readoutStep, readoutPartial, diagonalAction, perturbationAction, onAux,
          auxiliaryRows, readoutRows, hki]

private theorem foldl_partial {I S : Type*} [DecidableEq I] (step : S → I → S)
    (states : Finset I → S)
    (hstep : ∀ done i, i ∉ done → step (states done) i = states (insert i done))
    (xs : List I) (hn : xs.Nodup) (done : Finset I) (hd : ∀ i ∈ xs, i ∉ done) :
    xs.foldl step (states done) = states (done ∪ xs.toFinset) := by
  induction xs generalizing done with
  | nil => simp
  | cons i xs ih =>
      rw [List.foldl_cons, hstep done i (hd i (by simp))]
      rw [ih (List.nodup_cons.mp hn).2 _ (by
        intro j hj hm
        rcases Finset.mem_insert.mp hm with rfl | hj'
        · exact (List.nodup_cons.mp hn).1 hj
        · exact hd j (by simp [hj]) hj')]
      congr 1
      ext j
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
      simp only [or_assoc, or_left_comm]

/-- Process the source columns once each in the paper's order. -/
def sourceRound (α : K) (B : AuxMatrix K s p) (S : RestrictionState K s p) :
    RestrictionState K s p :=
  (List.finRange s).foldl (sourceStep α B) S

/-- Process the readout rows once each in the paper's order. -/
def readoutRound (α : K) (A : QueryMatrix K s p) (S : RestrictionState K s p) :
    RestrictionState K s p :=
  (List.finRange s).foldl (readoutStep α A) S

/-- All source steps scale the source block and add the new auxiliary block. -/
theorem sourceRound_roundState (α scale : K) (H B : AuxMatrix K s p) (T : ReadMatrix K s) :
    sourceRound α B (roundState scale H T) =
      roundState ((1 - α) * scale) (nextAux α scale H B) T := by
  have h := foldl_partial (sourceStep α B) (sourcePartial α scale H B T)
    (sourceStep_partial α scale H B T) (List.finRange s) (List.nodup_finRange s) ∅ (by simp)
  simpa [sourceRound, sourcePartial, roundState, List.toFinset_finRange] using h

/-- All readout steps update the mixed block by one matrix product. -/
theorem readoutRound_roundState (α scale : K) (A : QueryMatrix K s p) (H : AuxMatrix K s p)
    (T : ReadMatrix K s) :
    readoutRound α A (roundState scale H T) = roundState scale H (nextMixed α A H T) := by
  have h := foldl_partial (readoutStep α A) (readoutPartial α scale A H T)
    (readoutStep_partial α scale A H T) (List.finRange s) (List.nodup_finRange s) ∅ (by simp)
  simpa [readoutRound, readoutPartial, roundState, List.toFinset_finRange] using h

/-- The square-free state invariant after a complete round (Lemma 5.2). -/
theorem round_transition (α scale : K) (A : QueryMatrix K s p) (H B : AuxMatrix K s p)
    (T : ReadMatrix K s) :
    readoutRound α A (sourceRound α B (roundState scale H T)) =
      roundState ((1 - α) * scale) (nextAux α scale H B)
        (nextMixed α A (nextAux α scale H B) T) := by
  rw [sourceRound_roundState, readoutRound_roundState]

/-- Immediately after its own update, a readout row has the mixed coefficient
given by the round recurrence, regardless of the preceding distinct rows. -/
theorem readoutStep_observed (α scale : K) (A : QueryMatrix K s p) (H : AuxMatrix K s p)
    (T : ReadMatrix K s) (previous : List (Fin s)) (i c : Fin s)
    (hn : previous.Nodup) (hi : i ∉ previous) :
    (readoutStep α A (previous.foldl (readoutStep α A) (roundState scale H T)) i).mixed
        (readoutRow i) c = nextMixed α A H T i c := by
  have h := foldl_partial (readoutStep α A) (readoutPartial α scale A H T)
    (readoutStep_partial α scale A H T) previous hn ∅ (by simp)
  have hprefix : previous.foldl (readoutStep α A) (roundState scale H T) =
      readoutPartial α scale A H T previous.toFinset := by
    simpa [readoutPartial, roundState] using h
  rw [hprefix, readoutStep_partial α scale A H T _ _ (by simpa using hi)]
  simp [readoutPartial, readoutRows]

/-- The auxiliary coefficients after each round. `B u` is the input to round `u+1`. -/
def auxiliaryHistory (α g : K) (B : ℕ → AuxMatrix K s p) : ℕ → AuxMatrix K s p
  | 0 => 0
  | u + 1 => nextAux α (g * (1 - α) ^ u) (auxiliaryHistory α g B u) (B u)

/-- The mixed coefficients after each round. `A u` is the input to round `u+1`. -/
def mixedHistory (α g : K) (A : ℕ → QueryMatrix K s p) (B : ℕ → AuxMatrix K s p) :
    ℕ → ReadMatrix K s
  | 0 => 0
  | u + 1 => nextMixed α (A u) (auxiliaryHistory α g B (u + 1)) (mixedHistory α g A B u)

/-- Run the steps of the restriction from the state loaded by the one-hot values. -/
def runRestriction (α g : K) (A : ℕ → QueryMatrix K s p) (B : ℕ → AuxMatrix K s p) :
    ℕ → RestrictionState K s p
  | 0 => roundState g 0 0
  | u + 1 => readoutRound α (A u) (sourceRound α (B u) (runRestriction α g A B u))

/-- The state invariant across all rounds, with source scale `g(1-α)^u`. -/
theorem runRestriction_eq_roundState (α g : K) (A : ℕ → QueryMatrix K s p)
    (B : ℕ → AuxMatrix K s p) (u : ℕ) :
    runRestriction α g A B u = roundState (g * (1 - α) ^ u)
      (auxiliaryHistory α g B u) (mixedHistory α g A B u) := by
  induction u with
  | zero => simp [runRestriction, auxiliaryHistory, mixedHistory]
  | succ u ih =>
      rw [runRestriction, ih, round_transition]
      simp only [auxiliaryHistory, mixedHistory]
      congr 1
      rw [pow_succ]
      ring

section Recovery

variable {F : Type u} [Field F]

/-- Solve the triangular source recurrence for a prescribed auxiliary history. -/
def encodeSources (α g : F) (target : ℕ → AuxMatrix F s p) : ℕ → AuxMatrix F s p :=
  fun u k c => (target u k c - target (u + 1) k c) / (α * (g * (1 - α) ^ u))

/-- The reparameterization acts by a linear map on the right input family. -/
def encodeSourcesLinear (α g : F) : (ℕ → AuxMatrix F s p) →ₗ[F] (ℕ → AuxMatrix F s p) where
  toFun := encodeSources α g
  map_add' := by
    intro H J
    funext u k c
    change (H u k c + J u k c - (H (u + 1) k c + J (u + 1) k c)) /
          (α * (g * (1 - α) ^ u)) =
      (H u k c - H (u + 1) k c) / (α * (g * (1 - α) ^ u)) +
        (J u k c - J (u + 1) k c) / (α * (g * (1 - α) ^ u))
    rw [← add_div]
    congr 1
    ring
  map_smul' := by
    intro a H
    funext u k c
    change (a * H u k c - a * H (u + 1) k c) / (α * (g * (1 - α) ^ u)) =
      a * ((H u k c - H (u + 1) k c) / (α * (g * (1 - α) ^ u)))
    rw [← mul_sub, mul_div_assoc]

/-- The encoded source keys realize an arbitrary auxiliary history starting at zero. -/
theorem auxiliaryHistory_encodeSources (α g : F) (hα : α ≠ 0) (hg : g ≠ 0)
    (hlambda : 1 - α ≠ 0) (target : ℕ → AuxMatrix F s p) (hzero : target 0 = 0) (u : ℕ) :
    auxiliaryHistory α g (encodeSources α g target) u = target u := by
  induction u with
  | zero => simpa [auxiliaryHistory] using hzero.symm
  | succ u ih =>
      rw [auxiliaryHistory, ih]
      funext k c
      simp only [nextAux, encodeSources]
      have hden : α * (g * (1 - α) ^ u) ≠ 0 :=
        mul_ne_zero hα (mul_ne_zero hg (pow_ne_zero _ hlambda))
      field_simp [hden]
      ring

/-- Recover the hidden product from consecutive mixed readout blocks. -/
def recoverProduct (α : F) (previous current : ReadMatrix F s) : ReadMatrix F s :=
  fun i c => ((1 - α) * previous i c - current i c) / α

theorem recoverProduct_nextMixed (α : F) (hα : α ≠ 0) (A : QueryMatrix F s p)
    (H : AuxMatrix F s p) (T : ReadMatrix F s) :
    recoverProduct α T (nextMixed α A H T) = A * H := by
  funext i c
  simp only [recoverProduct, nextMixed]
  field_simp [hα]
  ring

/-- Independent rectangular products are recovered from the mixed readout
rows of consecutive restricted rounds by a fixed linear combination. -/
theorem recover_independent_products (α g : F) (hα : α ≠ 0) (hg : g ≠ 0)
    (hlambda : 1 - α ≠ 0) (A : ℕ → QueryMatrix F s p) (H : ℕ → AuxMatrix F s p)
    (hzero : H 0 = 0) (u : ℕ) (i c : Fin s) :
    let B := encodeSources α g H
    ((1 - α) * (runRestriction α g A B u).mixed (readoutRow i) c -
      (runRestriction α g A B (u + 1)).mixed (readoutRow i) c) / α =
      (A u * H (u + 1)) i c := by
  dsimp only
  rw [runRestriction_eq_roundState α g A _ u, runRestriction_eq_roundState α g A _ (u + 1)]
  change recoverProduct α (mixedHistory α g A (encodeSources α g H) u)
    (mixedHistory α g A (encodeSources α g H) (u + 1)) i c = (A u * H (u + 1)) i c
  rw [mixedHistory, auxiliaryHistory_encodeSources α g hα hg hlambda H hzero,
    recoverProduct_nextMixed α hα]

end Recovery

end MatrixComplexity.DeltaRule
