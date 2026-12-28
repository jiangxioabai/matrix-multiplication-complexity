import MatrixComplexityLean.SoftmaxRegisters
import MatrixComplexityLean.SoftmaxLowerBounds

/-!
# The Query Complexity of Softmax Sampling under a Min-Entropy Promise

Entry points for Theorems 2.2, 3.5, 4.4, 5.1 and Corollary 5.2.
The probability law and the expected cost refer to the same fixed
vocabulary, query and supplied integer cap. All constants are uniform
in these inputs. Only the sampling lower bound needs Chen33.
-/

noncomputable section
namespace MatrixComplexity.SoftmaxSampling

open OV Metropolis Metropolis.Grouped RationalSampling

variable {I J : Type} [Fintype I] [Fintype J]

def CorrectionSchedule [Nonempty I] [DecidableEq I] (s : I → ℤ) (d B : ℕ) : Prop :=
  let V := Fintype.card I
  let L := width V
  let t := runLength B d L
  let m := Fintype.card (ScoreGroup s)
  let e := (Fintype.equivFin (ScoreGroup s)).symm
  Registers s d L t ∧ ∀ a : ScoreGroup s,
    registerWork V d L t m (expectedTrials (∑ j, correctionWeights s d L B m e j))
      (expectedTrials (groupSize (scoreGroup s) a)) ≤ correctionCharge V d L t m

/-- Theorem 3.5, with the integer recurrence and retry charges. -/
theorem exact_draw [Nonempty I] [DecidableEq I] (W : Vocabulary I J) (y : Query J) {B : ℕ}
    (hv : 2 ≤ Fintype.card I) (hd : Fintype.card J = dimension (Fintype.card I))
    (hc : ValidCap W y B) :
    samplerLaw W y B = targetLaw W y ∧
    samplerMeanBound W y B ≤ wordConstant *
      ((Fintype.card J : ℝ) + B * (Fintype.card J : ℝ) *
        (Fintype.card J + (width (Fintype.card I) : ℝ))) ∧
    CorrectionSchedule (scores W y) (Fintype.card J) B := by
  obtain ⟨he,hw⟩ := exact_sampler_and_word_bound W y hv hd hc
  refine ⟨he,hw,registers_fit _ _ _ _ (score_bounds W y) (le_cover _), fun a => ?_⟩
  apply register_work_le
  · exact (correctionWeights_sum (scores W y) _ _ B _ _ (score_bounds W y) (le_cover _) hc.2).1
  · obtain ⟨i,hi⟩ := scoreGroup_surjective (scores W y) a
    exact Finset.card_pos.mpr ⟨i,(mem_fiber _ _ _).mpr hi⟩

/-- Theorem 2.2(c), deterministic part. The enumeration is supplied by
the row order of the stored matrix. -/
theorem greedy_upper (W : Vocabulary I J) (y : Query J)
    (hv : 2 ≤ Fintype.card I) (hd : Fintype.card J = dimension (Fintype.card I)) :
    ∃ (first : I) (rest : List I), (∀ i, i = first ∨ i ∈ rest) ∧ rest.length + 1 = Fintype.card I ∧
      (∀ i, scores W y i ≤ scores W y (scan (scores W y) first rest)) ∧
      greedyWork (Fintype.card J) rest.length ≤ 7 * Fintype.card I * Fintype.card J := by
  classical
  have hlen : (Finset.univ : Finset I).toList.length = Fintype.card I := by simp
  have hall : ∀ i : I, i ∈ (Finset.univ : Finset I).toList := by simp
  cases hx : (Finset.univ : Finset I).toList with
  | nil => rw [hx, List.length_nil] at hlen; omega
  | cons first rest =>
    rw [hx, List.length_cons] at hlen
    simp only [hx, List.mem_cons] at hall
    exact ⟨first,rest,hall,hlen,greedy_scan W y first rest hall hlen
      ((dimension_bounds _ hv).1.trans_eq hd.symm)⟩

variable {α τ σ ε : ℝ} {M : RAM} {P : Index}

/-- Theorems 4.4 and 5.1 on the far subclass simultaneously. The same
result holds when the cost guarantee covers the entire promise class. -/
theorem far_lower_bounds (hc : rOVC M) (chen : Chen33 M) (hp : M.indexed P)
    (ha : 0 < α) (ha' : α < 1) (ht : 0 ≤ τ) (ht' : τ < 1)
    (hs : 0 < σ) (hs' : σ ≤ 1) (he : 0 < ε) {f : Bool} (hb : OnPromise P α f) :
    (SampleCorrect P.law α τ → ¬ Fast P.bill (1-α-ε)) ∧
    (GreedyCorrect P.law α σ → ¬ Fast P.bill (1-ε)) :=
  ⟨sample_lower_bound hc chen hp ha ha' ht ht' he hb,
    greedy_far_lower_bound hc hp ha' hs hs' he hb⟩

/-- Theorem 2.2(b,c) as a restriction from the full promise. -/
theorem full_lower_bounds (hc : rOVC M) (chen : Chen33 M) (hp : M.indexed P)
    (ha : 0 < α) (ha' : α < 1) (ht : 0 ≤ τ) (ht' : τ < 1)
    (hs : 0 < σ) (hs' : σ ≤ 1) (he : 0 < ε) (hb : OnPromise P α false) :
    ((∀ {I J : Type} [Fintype I] [Fintype J] (W : Vocabulary I J) (y : Query J) (B : ℕ),
      2 ≤ Fintype.card I → Fintype.card J = dimension (Fintype.card I) → Admissible α W y B →
      IsLaw (P.law.answer W y B) ∧ tvDistance (P.law.answer W y B) (targetLaw W y) ≤ τ) →
        ¬ Fast P.bill (1-α-ε)) ∧
    ((∀ {I J : Type} [Fintype I] [Fintype J] (W : Vocabulary I J) (y : Query J) (B : ℕ),
      2 ≤ Fintype.card I → Fintype.card J = dimension (Fintype.card I) → Admissible α W y B →
      IsLaw (P.law.answer W y B) ∧ σ ≤ ∑ i ∈ winners W y, P.law.answer W y B i) →
        ¬ Fast P.bill (1-ε)) := by
  obtain ⟨h₁,h₂⟩ := far_lower_bounds hc chen hp ha ha' ht ht' hs hs' he hb
  exact ⟨fun H => h₁ (fun W y B hv hd h _ => H W y B hv hd h),
    fun H => h₂ (fun W y B hv hd h _ => H W y B hv hd h)⟩

/-- Corollary 5.2 on the padded greedy family with cap exactly 8.
Setting the family parameter to zero includes all m ≥ 2. -/
theorem cap_eight_separation (hc : rOVC M) (hi : M.indexed P)
    (hs : 0 < σ) (hs' : σ ≤ 1) (he : 0 < ε) :
    (∀ {J : Type} [Fintype J] {m : ℕ} (X : Fin m → J → Bool) (y : J → Bool),
      2 ≤ m → Fintype.card J + 4 ≤ dimension (4*m) →
      let k := Padded (GreedyToken (Fin m)) (J ⊕ Fin 4)
      let W := (greedyVocabulary X).pad k
      let h := (greedyInput y).pad k
      samplerLaw W h 8 = targetLaw W h ∧
      samplerMeanBound W h 8 ≤ 17 * wordConstant * (dimension (4*m):ℝ)^2 ∧
      samplerMeanBound W h 8 ≤ 17 * wordConstant * (width (4*m):ℝ)^4) ∧
    (OnGreedyFamily P 0 σ → ¬ Fast P.bill (1-ε)) := by
  refine ⟨?_, greedy_lower_bound hc hi (by norm_num : (0:ℝ) < 1) hs hs' he⟩
  intro J _ m X y hm hd
  letI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hv : Fintype.card (GreedyToken (Fin m)) = 4*m := by rw [greedy_size,Fintype.card_fin]
  have hV : 8 ≤ Fintype.card (GreedyToken (Fin m)) := by omega
  have hd' : Fintype.card (J ⊕ Fin 4) ≤ dimension (Fintype.card (GreedyToken (Fin m))) := by
    simpa only [Fintype.card_sum,Fintype.card_fin,hv] using hd
  have hcap : 8 ≤ (Fintype.card (GreedyToken (Fin m)):ℝ)^(1-(0:ℝ)) := by
    rw [sub_zero,Real.rpow_one]
    exact_mod_cast hV
  have ha := (greedy_legal X y hV hcap).1
  let k := Padded (GreedyToken (Fin m)) (J ⊕ Fin 4)
  have hb := (admissible_pad _ _ _ _ k).mpr ha
  have hdim := pad_dimension _ hd'
  have H := constant_cap_sampler _ _ (by omega : 2 ≤ Fintype.card (GreedyToken (Fin m)))
    hdim hb.2.1
  rw [hdim.trans (congrArg dimension hv), congrArg width hv] at H
  exact H

end MatrixComplexity.SoftmaxSampling
