import MatrixComplexityLean.SoftmaxEncoding
import MatrixComplexityLean.SoftmaxBlockingCosts

/-!
# One-sided certificates from the two indexing tasks

A call is determined by the advice, block and query. Its marginal
law averages over preprocessing and online randomness. Only one
designated call needs to succeed. No independence between calls
using the same preprocessed data is assumed.
-/

noncomputable section

namespace MatrixComplexity.SoftmaxSampling

open OV Metropolis

/-- The fixed-instance output laws of an indexed procedure. The work
restrictions on realizable procedures are separate from correctness. -/
structure IndexLaw where
  answer : {I J : Type} → [Fintype I] → [Fintype J] →
    Vocabulary I J → Query J → ℕ → I → ℝ

variable {I J : Type} [Fintype I] [Fintype J]

def winners (W : Vocabulary I J) (h : Query J) : Finset I := by
  classical
  exact Finset.univ.filter fun i => ∀ j, scores W h j ≤ scores W h i

theorem mem_winners (W : Vocabulary I J) (h : Query J) (i : I) :
    i ∈ winners W h ↔ ∀ j, scores W h j ≤ scores W h i := by
  classical
  simp [winners]

def Padded (I J : Type) [Fintype I] [Fintype J] : ℕ :=
  dimension (Fintype.card I) - Fintype.card J

def paddedAnswer (A : IndexLaw) (W : Vocabulary I J) (h : Query J) (B : ℕ) : I → ℝ :=
  A.answer (W.pad (Padded I J)) (h.pad (Padded I J)) B

def SampleCorrect (A : IndexLaw) (α τ : ℝ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (W : Vocabulary I J) (h : Query J) (B : ℕ),
    2 ≤ Fintype.card I → Fintype.card J = dimension (Fintype.card I) →
    Admissible α W h B → Far W h →
    IsLaw (A.answer W h B) ∧ tvDistance (A.answer W h B) (targetLaw W h) ≤ τ

def GreedyCorrect (A : IndexLaw) (α σ : ℝ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (W : Vocabulary I J) (h : Query J) (B : ℕ),
    2 ≤ Fintype.card I → Fintype.card J = dimension (Fintype.card I) →
    Admissible α W h B → Far W h →
    IsLaw (A.answer W h B) ∧ σ ≤ ∑ i ∈ winners W h, A.answer W h B i

theorem SampleCorrect.pad {A : IndexLaw} {α τ : ℝ} (hA : SampleCorrect A α τ)
    (W : Vocabulary I J) (h : Query J) (B : ℕ) (hv : 2 ≤ Fintype.card I)
    (hd : Fintype.card J ≤ dimension (Fintype.card I))
    (ha : Admissible α W h B) (hf : Far W h) :
    IsLaw (paddedAnswer A W h B) ∧ tvDistance (paddedAnswer A W h B) (targetLaw W h) ≤ τ := by
  let k := Padded I J
  have hp := hA (W.pad k) (h.pad k) B hv (pad_dimension _ hd)
    ((admissible_pad _ _ _ _ _).mpr ha) ((far_pad _ _ _).mpr hf)
  rw [targetLaw_pad] at hp
  exact hp

theorem GreedyCorrect.pad {A : IndexLaw} {α σ : ℝ} (hA : GreedyCorrect A α σ)
    (W : Vocabulary I J) (h : Query J) (B : ℕ) (hv : 2 ≤ Fintype.card I)
    (hd : Fintype.card J ≤ dimension (Fintype.card I))
    (ha : Admissible α W h B) (hf : Far W h) :
    IsLaw (paddedAnswer A W h B) ∧ σ ≤ ∑ i ∈ winners W h, paddedAnswer A W h B i := by
  let k := Padded I J
  have hp := hA (W.pad k) (h.pad k) B hv (pad_dimension _ hd)
    ((admissible_pad _ _ _ _ _).mpr ha) ((far_pad _ _ _).mpr hf)
  have hw : winners (W.pad k) (h.pad k) = winners W h := by
    ext i
    rw [mem_winners, mem_winners, scores_pad]
  rw [hw] at hp
  exact hp

namespace OV

variable {N m r : ℕ} {K A : Type} [Fintype K]

def orthogonalPair (X Y : Fin N → J → Bool) : Prop :=
  ∃ i j, Orthogonal (X i) (Y j)

/-- The tested score is recomputed by the reduction itself. -/
def taggedCheck (P : IndexLaw) (X : Fin m → K → Bool) (y : K → Bool)
    (r : ℕ) (threshold : ℤ) : ℝ :=
  let q := paddedAnswer P (taggedVocabulary r X) (taggedInput y) (tagCap m)
  ∑ tok ∈ pullbackEvent (r := r) (acceptEvent X y threshold), q tok

def greedyEvent (X : Fin m → J → Bool) (y : J → Bool) : Finset (GreedyToken (Fin m)) :=
  Finset.univ.filter fun i => greedyScore X y i = 1

def greedyCheck (P : IndexLaw) (X : Fin m → J → Bool) (y : J → Bool) : ℝ :=
  let q := paddedAnswer P (greedyVocabulary X) (greedyInput y) 8
  ∑ tok ∈ greedyEvent X y, q tok

def blockRows (hN : 0 < N) (X : Fin N → K → Bool) (b : Fin (blockCount N m)) :
    Fin m → K → Bool := fun i => X (blockEntry hN b i)

def sampleCertificate (P : IndexLaw) (hN : 0 < N) (m r R : ℕ)
    {X Y : Fin N → J → Bool} (F : MaxIPGapFamily A K X Y)
    (a : A) (b : Fin (blockCount N m)) (j : Fin N) : ℝ :=
  taggedCheck P (fun i => repeatCoordinates R (blockRows hN (F.left a) b i))
    (repeatCoordinates R (F.right a j)) r (R * F.low)

def greedyCertificate (P : IndexLaw) (hN : 0 < N) (m : ℕ)
    (X Y : Fin N → J → Bool) (b : Fin (blockCount N m)) (j : Fin N) : ℝ :=
  greedyCheck P (blockRows hN X b) (Y j)

theorem tag_call_correct {P : IndexLaw} {α τ : ℝ} (hP : SampleCorrect P α τ)
    (hα : 0 ≤ α) (hm : 0 < m) (hr : 0 < r)
    (hrep : ((2 * m * r : ℕ) : ℝ)^α ≤ r)
    (hd : Fintype.card K + 2 ≤ dimension (2 * m * r))
    (X : Fin m → K → Bool) (y : K → Bool) :
    let q := paddedAnswer P (taggedVocabulary r X) (taggedInput y) (tagCap m)
    IsLaw q ∧ tvDistance q (weightLaw (taggedDotWeight X y)) ≤ τ := by
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hsize : Fintype.card (TaggedToken (Fin m) r) = 2 * m * r := by rw [tag_size, Fintype.card_fin]
  have hV : 2 ≤ Fintype.card (TaggedToken (Fin m) r) := by
    rw [hsize]
    exact (Nat.le_mul_of_pos_right 2 hm).trans (Nat.le_mul_of_pos_right _ hr)
  have hdim : Fintype.card (K ⊕ Bool) ≤ dimension (Fintype.card (TaggedToken (Fin m) r)) := by
    simpa only [Fintype.card_sum, Fintype.card_bool, hsize] using hd
  obtain ⟨ha,hf⟩ := tagged_legal X y hα hr (by rw [hsize]; exact hrep)
  rw [Fintype.card_fin] at ha
  exact hP.pad _ _ _ hV hdim ha hf

/-- A distributed-PCP gap family is an external input. Each of its
coordinate blocks can be handled even when the last block is ragged. -/
theorem sample_block_reduction {P : IndexLaw} {α τ θ : ℝ} (hP : SampleCorrect P α τ)
    (hα : 0 ≤ α) (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (hrep : ((2 * m * r : ℕ) : ℝ)^α ≤ r)
    {X Y : Fin N → J → Bool} (F : MaxIPGapFamily A K X Y) (R gap : ℕ)
    (hd : R * Fintype.card K + 2 ≤ dimension (2 * m * r))
    (hg : (gap : ℤ) ≤ (R : ℤ) * (F.high - F.low))
    (htail : (m : ℝ) * (2 : ℝ)^(-(gap : ℤ)) ≤ θ) :
    (¬orthogonalPair X Y → ∀ a b j, sampleCertificate P hN m r R F a b j = 0) ∧
    (orthogonalPair X Y → ∃ a b j, 1 - τ - θ ≤ sampleCertificate P hN m r R F a b j) := by
  constructor
  · intro h a b j
    unfold sampleCertificate taggedCheck
    dsimp only
    apply no_certificate
    intro i
    rw [candidateScore, overlap_repeatCoordinates]
    exact mul_le_mul_of_nonneg_left (F.no_gap h a (blockEntry hN b i) j) (by positivity)
  · intro h
    obtain ⟨a, i, j, hi⟩ := F.yes_gap h
    obtain ⟨b, u, hu⟩ := blockEntry_covers hN hm i
    let W := fun l => repeatCoordinates R (blockRows hN (F.left a) b l)
    let y := repeatCoordinates R (F.right a j)
    have hdim : Fintype.card (Fin R × K) + 2 ≤ dimension (2 * m * r) := by
      simpa only [Fintype.card_prod, Fintype.card_fin] using hd
    obtain ⟨hq,hTV⟩ := tag_call_correct hP hα hm hr hrep hdim W y
    refine ⟨a, b, j, yes_certificate hr W y _ hq τ θ hTV _ u gap ?_ ?_⟩
    · unfold W y candidateScore blockRows
      rw [overlap_repeatCoordinates, hu]
      have hmul := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (R : ℤ))
      rw [mul_sub] at hg
      omega
    · simpa only [Fintype.card_fin] using htail

theorem greedy_block_reduction {P : IndexLaw} {α σ : ℝ} (hP : GreedyCorrect P α σ)
    (hN : 0 < N) (hm : 2 ≤ m) (hcap : 8 ≤ ((4 * m : ℕ) : ℝ)^(1 - α))
    (hd : Fintype.card J + 4 ≤ dimension (4 * m)) (X Y : Fin N → J → Bool) :
    (¬orthogonalPair X Y → ∀ b j, greedyCertificate P hN m X Y b j = 0) ∧
    (orthogonalPair X Y → ∃ b j, σ ≤ greedyCertificate P hN m X Y b j) := by
  letI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  constructor
  · intro h b j
    have he : greedyEvent (blockRows hN X b) (Y j) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro tok ht
      have h1 := (Finset.mem_filter.mp ht).2
      have heq := (greedyScore_eq_one_iff _ _ _).mp h1
      exact h ⟨blockEntry hN b tok.1, j, heq.2⟩
    simp only [greedyCertificate, greedyCheck, he, Finset.sum_empty]
  · rintro ⟨i, j, hi⟩
    obtain ⟨b, u, hu⟩ := blockEntry_covers hN (show 0 < m by omega) i
    refine ⟨b, j, ?_⟩
    let Z := blockRows hN X b
    have hsize : Fintype.card (GreedyToken (Fin m)) = 4 * m := by rw [greedy_size, Fintype.card_fin]
    have hV : 8 ≤ Fintype.card (GreedyToken (Fin m)) := by omega
    have hdim : Fintype.card (J ⊕ Fin 4) ≤ dimension (Fintype.card (GreedyToken (Fin m))) := by
      simpa only [Fintype.card_sum, Fintype.card_fin, hsize] using hd
    obtain ⟨ha, hf⟩ := greedy_legal Z (Y j) hV (α := α) (by rw [hsize]; exact hcap)
    obtain ⟨hq, hw⟩ := hP.pad _ _ _ (by omega) hdim ha hf
    have hpair : ∃ l, Orthogonal (Z l) (Y j) := ⟨u, by unfold Z blockRows; rw [hu]; exact hi⟩
    have hsub : winners (greedyVocabulary Z) (greedyInput (Y j)) ⊆ greedyEvent Z (Y j) := by
      intro tok ht
      have hmax := (mem_winners _ _ _).mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (greedy_dot_eq Z (Y j) tok).symm.trans
        ((greedy_maximizer_decides Z (Y j) tok hmax).mpr hpair)⟩
    exact hw.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hq.1 i))

end OV

end MatrixComplexity.SoftmaxSampling
