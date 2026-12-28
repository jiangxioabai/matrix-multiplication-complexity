import MatrixComplexityLean.SoftmaxInstance
import MatrixComplexityLean.SoftmaxReplicationParameters

/-!
# Legal inputs for the two indexing reductions

Both encoders store a matrix independent of the later query. In
particular the supplied cap is computed from the block size alone.
The dimension is completed by zero padding after encoding.
-/

noncomputable section

namespace MatrixComplexity.SoftmaxSampling

open OV Metropolis

variable {I J : Type*} [Fintype I] [Fintype J]

def Vocabulary.pad (W : Vocabulary I J) (k : ℕ) : Vocabulary I (J ⊕ Fin k) where
  row i := padZeros (W.row i)
  valid i j := by
    cases j with
    | inl x => exact W.valid i x
    | inr _ => exact Or.inr (Or.inl rfl)

def Query.pad (h : Query J) (k : ℕ) : Query (J ⊕ Fin k) where
  coord := padZeros h.coord
  valid j := by
    cases j with
    | inl x => exact h.valid x
    | inr _ => exact Or.inr (Or.inl rfl)

theorem scores_pad (W : Vocabulary I J) (h : Query J) (k : ℕ) :
    scores (W.pad k) (h.pad k) = scores W h :=
  funext fun _ => dotInt_padZeros _ _

theorem targetLaw_pad (W : Vocabulary I J) (h : Query J) (k : ℕ) :
    targetLaw (W.pad k) (h.pad k) = targetLaw W h := by
  rw [targetLaw, scores_pad]
  rfl

theorem admissible_pad (α : ℝ) (W : Vocabulary I J) (h : Query J) (B k : ℕ) :
    Admissible α (W.pad k) (h.pad k) B ↔ Admissible α W h B := by
  simp only [Admissible, Promise, ValidCap, targetLaw_pad]

theorem far_pad (W : Vocabulary I J) (h : Query J) (k : ℕ) :
    Far (W.pad k) (h.pad k) ↔ Far W h := by
  simp only [Far, targetLaw_pad]

theorem pad_dimension (d : ℕ) (h : Fintype.card J ≤ d) :
    Fintype.card (J ⊕ Fin (d - Fintype.card J)) = d := by
  rw [Fintype.card_sum, Fintype.card_fin, Nat.add_sub_of_le h]

theorem entropy_cap_le_card (V : ℕ) (hV : 0 < V) {α : ℝ} (ha : 0 ≤ α) :
    ⌈(V : ℝ)^(1 - α)⌉₊ ≤ V := by
  have hv : (1 : ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V from hV)
  apply Nat.ceil_le.mpr
  exact (Real.rpow_le_rpow_of_exponent_le hv (sub_le_self 1 ha)).trans_eq (Real.rpow_one _)

namespace OV

def taggedVocabulary (r : ℕ) (X : I → J → Bool) : Vocabulary (TaggedToken I r) (J ⊕ Bool) where
  row := taggedRow X
  valid i j := by classical exact Or.inr (taggedRow_binary X i j)

def taggedInput (y : J → Bool) : Query (J ⊕ Bool) where
  coord := taggedQuery y
  valid j := by
    cases j with
    | inl j => cases hy : y j <;> simp [Ternary, taggedQuery, bitInt, hy]
    | inr _ => exact Or.inr (Or.inr rfl)

def tagCap (m : ℕ) : ℕ := ⌈(8 / 5 : ℝ) * m⌉₊

theorem tag_size (I : Type*) [Fintype I] (r : ℕ) :
    Fintype.card (TaggedToken I r) = 2 * Fintype.card I * r := by
  simp [TaggedToken, Fintype.card_prod]
  <;> ring

theorem tagged_target (r : ℕ) (X : I → J → Bool) (y : J → Bool) :
    targetLaw (taggedVocabulary r X) (taggedInput y) = weightLaw (taggedDotWeight X y) := rfl

theorem tagged_legal [Nonempty I] [DecidableEq I] (X : I → J → Bool) (y : J → Bool)
    {α : ℝ} (ha : 0 ≤ α) {r : ℕ} (hr : 0 < r)
    (hrep : (Fintype.card (TaggedToken I r) : ℝ)^α ≤ r) :
    Admissible α (taggedVocabulary r X) (taggedInput y) (tagCap (Fintype.card I)) ∧
      Far (taggedVocabulary r X) (taggedInput y) := by
  letI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hupper : tagCap (Fintype.card I) ≤ ⌈(Fintype.card (TaggedToken I r) : ℝ)^(1 - α)⌉₊ := by
    rw [tag_size] at hrep ⊢
    exact rounded_cap_le _ _ _ Fintype.card_pos hr hrep
  refine ⟨⟨?_, ⟨hupper.trans (entropy_cap_le_card _ Fintype.card_pos ha), ?_⟩, hupper⟩, ?_⟩
  · intro i
    rw [tagged_target]
    exact tagged_minEntropy hr X y α hrep i
  · intro i
    rw [tagged_target]
    exact (taggedDotDensity_cap hr X y i).trans (Nat.le_ceil _)
  · rw [Far, tagged_target]
    exact le_trans (by norm_num : (1 / 4 : ℝ) ≤ 3 / 10) (tagged_tv_far hr X y)

def greedyVocabulary (X : I → J → Bool) : Vocabulary (GreedyToken I) (J ⊕ Fin 4) where
  row := greedyRow X
  valid := greedyRow_ternary X

def greedyInput (y : J → Bool) : Query (J ⊕ Fin 4) where
  coord := greedyQuery y
  valid j := Or.inr (greedyQuery_binary y j)

theorem greedy_size (I : Type*) [Fintype I] : Fintype.card (GreedyToken I) = 4 * Fintype.card I := by
  simp [GreedyToken, Fintype.card_prod]
  <;> ring

theorem greedy_target (X : I → J → Bool) (y : J → Bool) :
    targetLaw (greedyVocabulary X) (greedyInput y) = weightLaw (greedyWeight X y) := by
  have hs : scores (greedyVocabulary X) (greedyInput y) = greedyScore X y :=
    funext (greedy_dot_eq X y)
  rw [targetLaw, hs]
  rfl

theorem greedy_legal [Nonempty I] [DecidableEq I] (X : I → J → Bool) (y : J → Bool)
    {α : ℝ} (hsize : 8 ≤ Fintype.card (GreedyToken I))
    (hα : 8 ≤ (Fintype.card (GreedyToken I) : ℝ)^(1 - α)) :
    Admissible α (greedyVocabulary X) (greedyInput y) 8 ∧
      Far (greedyVocabulary X) (greedyInput y) := by
  have hV : 0 < (Fintype.card (GreedyToken I) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he : (Fintype.card (GreedyToken I) : ℝ)^(1 - α) =
      (Fintype.card (GreedyToken I) : ℝ) * (Fintype.card (GreedyToken I) : ℝ)^(-α) := by
    rw [sub_eq_add_neg, Real.rpow_add hV, Real.rpow_one]
  refine ⟨⟨?_, ⟨hsize, ?_⟩, ?_⟩, ?_⟩
  · intro i
    rw [greedy_target]
    exact (mul_le_mul_iff_of_pos_left hV).mp
      ((greedy_density_cap_eight X y i).trans (hα.trans_eq he))
  · intro i
    rw [greedy_target]
    simpa only [Nat.cast_ofNat] using greedy_density_cap_eight X y i
  · have h := hα.trans (Nat.le_ceil _)
    exact_mod_cast h
  · rw [Far, greedy_target]
    exact le_trans (by norm_num : (1 / 4 : ℝ) ≤ 3 / 8) (greedy_tv_far X y)

end OV

end MatrixComplexity.SoftmaxSampling
