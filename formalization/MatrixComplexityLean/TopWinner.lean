import MatrixComplexityLean.TopEmbedding

/-! # A local test for many products in a single batch -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]

variable {g m n b r c d l : ℕ} {rev : Bool} {F V B : Type} [Fintype F] [Fintype V] [Fintype B]

abbrev Label (g : ℕ) (B : Type) (l : ℕ) := Fin g ⊕ ((Fin g × B) ⊕ Fin l)
abbrev Rows (g m : ℕ) := Fin g × Fin m

def duel (q w : F → Wire V) (x : Data V) :=
  ∑ a, Wire.read x (q a) * Wire.read x (w a)

theorem duel_cont (q w : F → Wire V) : Continuous (duel q w) := by
  have h (u : Wire V) : Continuous (fun x : Data V => Wire.read x u) := by
    cases u <;> simp only [Wire.read] <;> fun_prop
  exact continuous_finsetSum _ (fun a _ => (h _).mul (h _))

/-- At zero the foreign labels lose strictly. Finitely many strict
inequalities persist on the same open set for all rows. -/
theorem winner {P : Data (Batch r c d) → Data Y} (hp : Target P l rev)
    (q : Rows g m → F → Wire V) (w : Label g B l → F → Wire V)
    (hr : g * m ≤ r) (hc : g + (g * Fintype.card B + l) ≤ c) (hd : Fintype.card F ≤ d)
    (ha : ∀ t i x, 0 ≤ duel (q (t,i)) (w (.inl t)) x)
    (ho : ∀ t i v, v ≠ t →
      duel (q (t,i)) (w (.inl v)) 0 < duel (q (t,i)) (w (.inl t)) 0)
    (hf : ∀ t i v j, v ≠ t →
      duel (q (t,i)) (w (.inr (.inl (v,j)))) 0 < duel (q (t,i)) (w (.inl t)) 0)
    (hh : ∀ t i h,
      duel (q (t,i)) (w (.inl t)) 0 < duel (q (t,i)) (w (.inr (.inr h))) 0) :
    ∃ (e : Rows g m ↪ Fin r) (a : Label g B l ↪ Fin c) (k : F ↪ Fin d)
      (p : Data Y → Prop) (D : Set (Data V)), IsOpen D ∧ 0 ∈ D ∧
      ∀ x ∈ D, p (P (flipBatch rev (packed e a k q w x))) ↔
      ∀ t i j, duel (q (t,i)) (w (.inr (.inl (t,j)))) x ≤ duel (q (t,i)) (w (.inl t)) x := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Rows g m) (β := Fin r)
    (by simpa [Rows] using hr)
  obtain ⟨k⟩ := Function.Embedding.nonempty_of_card_le (α := F) (β := Fin d)
    (by simpa using hd)
  obtain ⟨a,ah⟩ := labels (C := (Fin g × B) ⊕ Fin l) (g := g) (c := c) (by simpa using hc)
  let H := Finset.univ.image (fun j : Fin l => a (.inr (.inr j)))
  have hcard : H.card = l := by
    unfold H
    rw [Finset.card_image_of_injective _ (by
      intro i j hij
      simpa using hij),Finset.card_univ,Fintype.card_fin]
  have hA (t) : a (.inl t) ∉ H := by simp [H]
  have hB (t j) : a (.inr (.inl (t,j))) ∉ H := by simp [H]
  choose p hp' using fun t i => hp.2 (e (t,i)) (a (.inl t)) H hcard (hA t)
  let f (t : Fin g) (i : Fin m) (j) := duel (q (t,i)) (w j)
  have near (t i j u) (h : f t i j 0 < f t i u 0) :
      ∀ᶠ x in 𝓝 0, f t i j x < f t i u x :=
    (isOpen_lt (duel_cont _ _) (duel_cont _ _)).mem_nhds h
  have good : ∀ᶠ x in 𝓝 0, ∀ t i,
      (∀ v, v ≠ t → f t i (.inl v) x < f t i (.inl t) x) ∧
      (∀ v j, v ≠ t → f t i (.inr (.inl (v,j))) x < f t i (.inl t) x) ∧
      (∀ h, f t i (.inl t) x < f t i (.inr (.inr h)) x) := by
    refine eventually_all.mpr fun t => eventually_all.mpr fun i => Filter.Eventually.and
      (eventually_all.mpr fun v => ?_) (Filter.Eventually.and
      (eventually_all.mpr fun v => eventually_all.mpr fun j => ?_)
      (eventually_all.mpr fun h => near _ _ _ _ (hh t i h)))
    · by_cases he : v = t
      · exact Eventually.of_forall (fun _ hv => (hv he).elim)
      · exact (near _ _ _ _ (ho t i v he)).mono fun _ h _ => h
    · by_cases he : v = t
      · exact Eventually.of_forall (fun _ hv => (hv he).elim)
      · exact (near _ _ _ _ (hf t i v j he)).mono fun _ h _ => h
  obtain ⟨D,hD,hopen,hzero⟩ := mem_nhds_iff.mp good
  refine ⟨e,a,k,fun y => ∀ t i, p t i y,D,hopen,hzero,?_⟩
  intro x hx
  refine forall_congr' fun t => forall_congr' fun i => ?_
  obtain ⟨u,v,z⟩ := hD hx t i
  rw [hp' t i _ (by
    intro j hj
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hj
    rw [packed_score,packed_score]
    exact z s)]
  constructor
  · intro h j
    have ht := (h _ (hB t j)).1
    rw [packed_score,packed_score] at ht
    exact ht
  · intro h j hj
    unfold leads
    rw [packed_score]
    by_cases hj' : j ∈ range a
    · obtain ⟨s,rfl⟩ := hj'
      rw [packed_score]
      rcases s with t' | (⟨t',j⟩ | j)
      · by_cases he : t' = t
        · subst t'; exact ⟨le_rfl,fun _ => le_rfl⟩
        · exact ⟨(u _ he).le,fun hl => ((u _ he).ne hl).elim⟩
      · refine ⟨?_,fun _ => after_anchor a ah t _ (by simp)⟩
        by_cases he : t' = t
        · subst t'; exact h j
        · exact (v _ j he).le
      · exact (hj (Finset.mem_image_of_mem _ (Finset.mem_univ j))).elim
    · rw [packed_zero _ _ _ _ _ _ _ _ hj']
      exact ⟨ha _ _ _,fun _ => after_anchor a ah t _ (fun v h => hj' ⟨_,h.symm⟩)⟩

end MatrixComplexity.BatchedTop1
