import MatrixComplexityLean.PreprocessedScoreRecovery
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.GDelta.Basic

/-!
# The exceptional key set for preprocessed softmax attention

The recovery proof uses the first coordinate of each key and the sums of
those coordinates over increasing pairs. Each equality between distinct
indices is the kernel of a nonzero linear functional on the key space.
-/

namespace MatrixComplexity.PreprocessedAttention

open Set MeasureTheory

abbrev KeySpace (N d : ℕ) := (Fin N × Fin (d + 1)) → ℝ

def firstKeyFrequency {N d : ℕ} (keys : KeySpace N d) (i : Fin N) : ℝ := keys (i, 0)

/-- The frequency hypotheses in the score recovery lemma. -/
def GenericPreprocessedKeys {N d : ℕ} (keys : KeySpace N d) : Prop :=
  Function.Injective (firstKeyFrequency keys) ∧
    Set.InjOn (fun p : Fin N × Fin N => firstKeyFrequency keys p.1 + firstKeyFrequency keys p.2)
      (↑(increasingKeyPairs (Fin N)) : Set (Fin N × Fin N))

def nonGenericKeySet (N d : ℕ) : Set (KeySpace N d) := {keys | ¬ GenericPreprocessedKeys keys}

abbrev DistinctKeyIndices (N : ℕ) := {p : Fin N × Fin N // p.1 ≠ p.2}

abbrev DistinctKeyPairs (N : ℕ) := {pq : (Fin N × Fin N) × (Fin N × Fin N) //
  pq.1 ∈ increasingKeyPairs (Fin N) ∧ pq.2 ∈ increasingKeyPairs (Fin N) ∧ pq.1 ≠ pq.2}

abbrev KeyCollisionIndex (N : ℕ) := DistinctKeyIndices N ⊕ DistinctKeyPairs N

private def keyCoordinateMap {N d : ℕ} (i : Fin N) : KeySpace N d →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (i, (0 : Fin (d + 1)))

def keyCollisionFunctional {N : ℕ} (d : ℕ) (c : KeyCollisionIndex N) : KeySpace N d →L[ℝ] ℝ :=
  match c with
  | .inl p => keyCoordinateMap p.val.1 - keyCoordinateMap p.val.2
  | .inr pq =>
    (keyCoordinateMap pq.val.1.1 + keyCoordinateMap pq.val.1.2) -
      (keyCoordinateMap pq.val.2.1 + keyCoordinateMap pq.val.2.2)

def keyCollisionHyperplane {N : ℕ} (d : ℕ) (c : KeyCollisionIndex N) : Set (KeySpace N d) :=
  ((keyCollisionFunctional d c).ker : Set (KeySpace N d))

private theorem exists_pair_endpoint {I : Type*} [LinearOrder I] (p q : I × I)
    (hp : p.1 < p.2) (hq : q.1 < q.2) (hne : p ≠ q) :
    ∃ i, (i = p.1 ∨ i = p.2) ∧ i ≠ q.1 ∧ i ≠ q.2 := by
  classical
  by_contra hex
  have hInc (i : I) (hi : i = p.1 ∨ i = p.2) : i = q.1 ∨ i = q.2 := by
    by_contra h
    exact hex ⟨i, hi, fun heq => h (.inl heq), fun heq => h (.inr heq)⟩
  rcases hInc p.1 (.inl rfl) with h₁ | h₁ <;> rcases hInc p.2 (.inr rfl) with h₂ | h₂
  · exact hp.ne (h₁.trans h₂.symm)
  · exact hne (Prod.ext h₁ h₂)
  · exact hq.not_gt (show q.2 < q.1 by simpa only [h₁, h₂] using hp)
  · exact hp.ne (h₁.trans h₂.symm)

private theorem keyCollisionFunctional_attains_one {N : ℕ} (d : ℕ) (c : KeyCollisionIndex N) :
    ∃ keys : KeySpace N d, keyCollisionFunctional d c keys = 1 := by
  cases c with
  | inl p =>
    refine ⟨fun i => if i.1 = p.val.1 then 1 else 0, ?_⟩
    change (if p.val.1 = p.val.1 then (1 : ℝ) else 0) -
      (if p.val.2 = p.val.1 then 1 else 0) = 1
    simp [p.prop.symm]
  | inr pq =>
    let p := pq.val.1
    let q := pq.val.2
    have hp : p.1 < p.2 := by simpa only [p, increasingKeyPairs, Finset.mem_filter, Finset.mem_univ,
      true_and] using pq.prop.1
    have hq : q.1 < q.2 := by simpa only [q, increasingKeyPairs, Finset.mem_filter, Finset.mem_univ,
      true_and] using pq.prop.2.1
    obtain ⟨i, hi, hi₁, hi₂⟩ := exists_pair_endpoint p q hp hq pq.prop.2.2
    let value (j : Fin N) : ℝ := if j = i then 1 else 0
    refine ⟨fun j => value j.1, ?_⟩
    change value p.1 + value p.2 - (value q.1 + value q.2) = 1
    have hP : value p.1 + value p.2 = 1 := by
      rcases hi with heq | heq
      · simp [value, heq, hp.ne']
      · simp [value, heq, hp.ne]
    rw [hP]
    simp [value, hi₁.symm, hi₂.symm]

theorem keyCollisionHyperplane_proper {N : ℕ} (d : ℕ) (c : KeyCollisionIndex N) :
    (keyCollisionFunctional d c).ker ≠ ⊤ := by
  intro htop
  obtain ⟨keys, hvalue⟩ := keyCollisionFunctional_attains_one d c
  have hmem : keys ∈ (keyCollisionFunctional d c).ker := by rw [htop]; exact Submodule.mem_top
  have hzero : keyCollisionFunctional d c keys = 0 := LinearMap.mem_ker.mp hmem
  exact one_ne_zero (hvalue.symm.trans hzero)

theorem nonGenericKeySet_eq_hyperplanes (N d : ℕ) :
    nonGenericKeySet N d = ⋃ c : KeyCollisionIndex N, keyCollisionHyperplane d c := by
  classical
  ext keys
  change (¬ GenericPreprocessedKeys keys) ↔ _
  rw [mem_iUnion]
  constructor
  · intro hbad
    by_contra h
    apply hbad
    constructor
    · intro i j heq
      by_contra hij
      apply h
      refine ⟨.inl ⟨(i, j), hij⟩, ?_⟩
      change firstKeyFrequency keys i - firstKeyFrequency keys j = 0
      exact sub_eq_zero.mpr heq
    · intro p hp q hq heq
      by_contra hpq
      apply h
      refine ⟨.inr ⟨(p, q), hp, hq, hpq⟩, ?_⟩
      change firstKeyFrequency keys p.1 + firstKeyFrequency keys p.2 -
        (firstKeyFrequency keys q.1 + firstKeyFrequency keys q.2) = 0
      exact sub_eq_zero.mpr heq
  · rintro ⟨c, hc⟩ ⟨hFirst, hPairs⟩
    cases c with
    | inl p =>
      change firstKeyFrequency keys p.val.1 - firstKeyFrequency keys p.val.2 = 0 at hc
      exact p.prop (hFirst (sub_eq_zero.mp hc))
    | inr pq =>
      change firstKeyFrequency keys pq.val.1.1 + firstKeyFrequency keys pq.val.1.2 -
        (firstKeyFrequency keys pq.val.2.1 + firstKeyFrequency keys pq.val.2.2) = 0 at hc
      exact pq.prop.2.2 (hPairs pq.prop.1 pq.prop.2.1 (sub_eq_zero.mp hc))

theorem isClosed_nonGenericKeySet (N d : ℕ) : IsClosed (nonGenericKeySet N d) := by
  rw [nonGenericKeySet_eq_hyperplanes]
  exact isClosed_iUnion_of_finite fun c => (keyCollisionFunctional d c).isClosed_ker

theorem volume_nonGenericKeySet (N d : ℕ) : volume (nonGenericKeySet N d) = 0 := by
  rw [nonGenericKeySet_eq_hyperplanes]
  apply measure_iUnion_null
  intro c
  exact Measure.addHaar_submodule volume _ (keyCollisionHyperplane_proper d c)

theorem isNowhereDense_nonGenericKeySet (N d : ℕ) : IsNowhereDense (nonGenericKeySet N d) := by
  unfold IsNowhereDense
  rw [(isClosed_nonGenericKeySet N d).closure_eq]
  exact (volume : Measure (KeySpace N d)).interior_eq_empty_of_null (volume_nonGenericKeySet N d)

theorem ae_genericPreprocessedKeys (N d : ℕ) :
    ∀ᵐ keys ∂(volume : Measure (KeySpace N d)), GenericPreprocessedKeys keys := by
  rw [ae_iff]
  exact volume_nonGenericKeySet N d

theorem isOpen_genericPreprocessedKeySet (N d : ℕ) :
    IsOpen {keys : KeySpace N d | GenericPreprocessedKeys keys} := by
  have hCompl : {keys : KeySpace N d | GenericPreprocessedKeys keys} = (nonGenericKeySet N d)ᶜ := by
    ext keys
    change GenericPreprocessedKeys keys ↔ ¬ ¬ GenericPreprocessedKeys keys
    exact not_not.symm
  rw [hCompl]
  exact (isClosed_nonGenericKeySet N d).isOpen_compl

theorem dense_genericPreprocessedKeySet (N d : ℕ) :
    Dense {keys : KeySpace N d | GenericPreprocessedKeys keys} :=
  (volume : Measure (KeySpace N d)).dense_of_ae (ae_genericPreprocessedKeys N d)

end MatrixComplexity.PreprocessedAttention
