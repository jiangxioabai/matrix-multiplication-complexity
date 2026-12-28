import MatrixComplexityLean.SoftmaxSeeds

/-!
# Acceptance of a complete sweep

Each existential quantifier in a sweep is a finite OR. The RAM checks
only the row it obtained, so a test does not enumerate a vocabulary.
-/

noncomputable section
namespace MatrixComplexity.SoftmaxSampling.OV

open Filter Metropolis

variable {I J K A : Type} [Fintype I] [Fintype J] [Fintype K]
variable {P : Index} {α τ σ θ : ℝ} {N m r : ℕ}

def OnPromise (P : Index) (α : ℝ) (farOnly : Bool) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (W : Vocabulary I J) (y : Query J) (B : ℕ),
    2 ≤ Fintype.card I → Fintype.card J = dimension (Fintype.card I) →
    Admissible α W y B → (farOnly = true → Far W y) → Expected P W y B

theorem OnPromise.pad {f : Bool} (H : OnPromise P α f)
    (W : Vocabulary I J) (y : Query J) (B : ℕ)
    (hv : 2 ≤ Fintype.card I) (hd : Fintype.card J ≤ dimension (Fintype.card I))
    (ha : Admissible α W y B) (hf : Far W y) : Paid P W y B :=
  H _ _ _ hv (pad_dimension _ hd) ((admissible_pad _ _ _ _ _).mpr ha)
    (fun _ => (far_pad _ _ _).mpr hf)

def OnGreedyFamily (P : Index) (α σ : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] {m : ℕ} (X : Fin m → J → Bool) (y : J → Bool),
    2 ≤ m → 8 ≤ ((4 * m : ℕ):ℝ)^(1-α) → Fintype.card J + 4 ≤ dimension (4*m) →
    let W := greedyVocabulary X
    let h := greedyInput y
    let p := paddedAnswer P.law W h 8
    Paid P W h 8 ∧ IsLaw p ∧ σ ≤ ∑ tok ∈ winners W h, p tok

theorem family_of_far {f : Bool} (hp : OnPromise P α f) (hP : GreedyCorrect P.law α σ) :
    OnGreedyFamily P α σ := by
  intro J _ m X y hm hcap hd
  letI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hv : Fintype.card (GreedyToken (Fin m)) = 4 * m := by rw [greedy_size, Fintype.card_fin]
  have hd' : Fintype.card (J ⊕ Fin 4) ≤ dimension (Fintype.card (GreedyToken (Fin m))) := by
    simpa only [Fintype.card_sum, Fintype.card_fin, hv] using hd
  obtain ⟨ha,hf⟩ := greedy_legal X y (by omega) (α := α) (by rw [hv]; exact hcap)
  exact ⟨hp.pad _ _ _ (by omega) hd' ha hf, hP.pad _ _ _ (by omega) hd' ha hf⟩

def greedySweep (P : Index) (hN : 0 < N) (m : ℕ) (d : Clock)
    (X Y : Fin N → J → Bool) (z : ℕ) : Prop :=
  ∃ (b : Fin (blockCount N m)) (j : Fin N),
    reports P (greedyVocabulary (blockRows hN X b)) (greedyInput (Y j)) 8
      (greedyEvent (blockRows hN X b) (Y j)) (d.limit (4*m)) z

def sampledSweep (P : Index) (hN : 0 < N) (m r : ℕ) (d : Clock)
    {X Y : Fin N → J → Bool} (F : MaxIPGapFamily A K X Y) (z : ℕ) : Prop :=
  ∃ (a : A) (b : Fin (blockCount N m)) (j : Fin N),
    let Z := fun i => repeatCoordinates 8 (blockRows hN (F.left a) b i)
    let y := repeatCoordinates 8 (F.right a j)
    reports P (taggedVocabulary r Z) (taggedInput y) (tagCap m)
      (pullbackEvent (acceptEvent Z y (8 * F.low))) (d.limit (2*m*r)) z

def Pass (q : Prop) (U : Tapes) (E : ℕ → Prop) (θ : ℝ) : Prop :=
  (¬ q → ∀ z, ¬ E z) ∧ (q → 2*θ ≤ U.prob E)

/-- This argument uses only the greedy family with the supplied cap 8. -/
theorem greedy_pass (hP : OnGreedyFamily P α σ) (hN : 0 < N)
    (X Y : Fin N → J → Bool) (d : Clock)
    (hm : 2 ≤ m) (hcap : 8 ≤ ((4*m : ℕ):ℝ)^(1-α)) (hd : Fintype.card J + 4 ≤ dimension (4*m))
    (hθ : 3*θ ≤ σ) (ht : P.bill.online (4*m) ≤ θ * d.limit (4*m)) :
    Pass (orthogonalPair X Y) (P.tapes (4*m) (d.limit (4*m))) (greedySweep P hN m d X Y) θ := by
  constructor
  · rintro h z ⟨b,j,tok,he,_⟩
    have h1 := (Finset.mem_filter.mp he).2
    have h2 := (greedyScore_eq_one_iff _ _ _).mp h1
    exact h ⟨blockEntry hN b tok.1, j, h2.2⟩
  · rintro ⟨i,j,hij⟩
    obtain ⟨b,u,hu⟩ := blockEntry_covers hN (show 0 < m by omega) i
    let Z := blockRows hN X b
    obtain ⟨paid,hq,hw⟩ := hP Z (Y j) hm hcap hd
    have hv : Fintype.card (GreedyToken (Fin m)) = 4*m := by rw [greedy_size,Fintype.card_fin]
    have hpair : ∃ l, Orthogonal (Z l) (Y j) :=
      ⟨u, by unfold Z blockRows; rw [hu]; exact hij⟩
    have hsub : winners (greedyVocabulary Z) (greedyInput (Y j)) ⊆ greedyEvent Z (Y j) := by
      intro tok hh
      have hmax := (mem_winners _ _ _).mp hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (greedy_dot_eq Z (Y j) tok).symm.trans
        ((greedy_maximizer_decides Z (Y j) tok hmax).mpr hpair)⟩
    refine le_trans (designated_call P _ _ _ (greedyEvent Z (Y j)) paid hv d ht ?_)
      (Tapes.mono _ (fun z hz => ⟨b,j,hz⟩))
    exact (hθ.trans hw).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hq.1 i))

theorem sample_pass {f : Bool} (hp : OnPromise P α f) (hP : SampleCorrect P.law α τ)
    (ha : 0 ≤ α) (hN : 0 < N) {X Y : Fin N → J → Bool} (F : MaxIPGapFamily A K X Y) (d : Clock)
    (hm : 0 < m) (hr : 0 < r) (hrep : ((2*m*r:ℕ):ℝ)^α ≤ r)
    (hd : 8 * Fintype.card K + 2 ≤ dimension (2*m*r))
    (gap : ℕ) (hg : (gap:ℤ) ≤ 8*(F.high-F.low))
    (htail : (m:ℝ) * (2:ℝ)^(-(gap:ℤ)) ≤ θ)
    (hθ : 3*θ ≤ 1-τ-θ) (ht : P.bill.online (2*m*r) ≤ θ * d.limit (2*m*r)) :
    Pass (orthogonalPair X Y) (P.tapes (2*m*r) (d.limit (2*m*r))) (sampledSweep P hN m r d F) θ := by
  constructor
  · rintro h z ⟨a,b,j,tok,he,_⟩
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).2).2
    rw [candidateScore, overlap_repeatCoordinates] at h1
    exact not_lt_of_ge (mul_le_mul_of_nonneg_left
      (F.no_gap h a (blockEntry hN b tok.1) j) (by positivity : 0 ≤ ((8:ℕ):ℤ))) h1
  · intro hy
    obtain ⟨a,b,j,hj⟩ := (sample_block_reduction hP ha hN hm hr hrep F 8 gap hd
      (by simpa using hg) htail).2 hy
    let Z := fun i => repeatCoordinates 8 (blockRows hN (F.left a) b i)
    let y := repeatCoordinates 8 (F.right a j)
    letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hv : Fintype.card (TaggedToken (Fin m) r) = 2*m*r := by rw [tag_size, Fintype.card_fin]
    have hd' : Fintype.card ((Fin 8 × K) ⊕ Bool) ≤
        dimension (Fintype.card (TaggedToken (Fin m) r)) := by
      simpa only [Fintype.card_sum,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin,hv] using hd
    obtain ⟨ha',hf⟩ := tagged_legal Z y ha hr (by rw [hv]; exact hrep)
    rw [Fintype.card_fin] at ha'
    have hv2 : 2 ≤ Fintype.card (TaggedToken (Fin m) r) := by
      rw [hv]
      exact (Nat.le_mul_of_pos_right 2 hm).trans (Nat.le_mul_of_pos_right _ hr)
    have H := hp.pad _ _ _ hv2 hd' ha' hf
    let E := pullbackEvent (r := r) (acceptEvent Z y (8*F.low))
    exact (designated_call P _ _ _ E H hv d ht (hθ.trans hj)).trans
      (Tapes.mono _ (fun z hz => ⟨a,b,j,hz⟩))

end MatrixComplexity.SoftmaxSampling.OV
