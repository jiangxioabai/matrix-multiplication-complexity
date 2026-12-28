import MatrixComplexityLean.TopEmbedding

/-! # The exact row order and both Top-k conventions -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]

variable {g m n b r c d l : ℕ} {rev : Bool} {F V B : Type} [Fintype F] [Fintype V] [Fintype B]

variable {k : ℕ}

theorem leads_total (s : Data (Fin c)) (i j : Fin c) :
    leads s i j ∨ leads s j i := by
  rcases lt_trichotomy (s i) (s j) with h|h|h
  · exact Or.inr ⟨h.le,fun e => (h.ne e).elim⟩
  · rcases le_total i j with hij|hji
    · exact Or.inl ⟨h.ge,fun _ => hij⟩
    · exact Or.inr ⟨h.le,fun _ => hji⟩
  · exact Or.inl ⟨h.le,fun e => (h.ne e).elim⟩

theorem leads_trans {s : Data (Fin c)} {i j k : Fin c} (h : leads s i j) (g : leads s j k) :
    leads s i k := by
  refine ⟨g.1.trans h.1,fun e => ?_⟩
  have ha := h.1.antisymm (e.ge.trans g.1)
  exact (h.2 ha).trans (g.2 (e.trans ha.symm))

theorem leads_antisymm {s : Data (Fin c)} {i j : Fin c} (h : leads s i j) (g : leads s j i) :
    i = j :=
  (h.2 (h.1.antisymm g.1)).antisymm (g.2 (g.1.antisymm h.1))

open Classical in
def earlier (s : Data (Fin c)) (a : Fin c) : Finset (Fin c) :=
  Finset.univ.filter fun j => ¬leads s a j

@[simp] theorem mem_earlier {s : Data (Fin c)} {a j : Fin c} :
    j ∈ earlier s a ↔ ¬leads s a j := by simp [earlier]

theorem earlier_lt (s : Data (Fin c)) (a : Fin c) : (earlier s a).card < c := by
  apply lt_of_lt_of_eq _ (show (Finset.univ : Finset (Fin c)).card = c by simp)
  apply Finset.card_lt_card
  refine ⟨Finset.subset_univ _,fun h => ?_⟩
  exact mem_earlier.mp (h (Finset.mem_univ a)) ⟨le_rfl,fun _ => le_rfl⟩

theorem earlier_mono (s : Data (Fin c)) (i j : Fin c) :
    (earlier s i).card ≤ (earlier s j).card ↔ leads s i j := by
  constructor
  · intro h
    by_contra hn
    have hr := (leads_total s i j).resolve_left hn
    exact (Finset.card_lt_card (show earlier s j ⊂ earlier s i from
      ⟨fun a ha => mem_earlier.mpr fun hi => mem_earlier.mp ha (leads_trans hr hi),
        fun h => mem_earlier.mp (h (mem_earlier.mpr hn)) ⟨le_rfl,fun _ => le_rfl⟩⟩)).not_ge h
  · intro h
    exact Finset.card_le_card fun a ha =>
      mem_earlier.mpr fun hj => mem_earlier.mp ha (leads_trans h hj)

def place (s : Data (Fin c)) : Equiv.Perm (Fin c) :=
  Equiv.ofBijective (fun a => ⟨_,earlier_lt s a⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro a b h
      have he : (earlier s a).card = (earlier s b).card := congrArg Fin.val h
      exact leads_antisymm ((earlier_mono ..).mp he.le) ((earlier_mono ..).mp he.ge),rfl⟩)

theorem place_le (s : Data (Fin c)) (i j : Fin c) :
    place s i ≤ place s j ↔ leads s i j := earlier_mono s i j

theorem place_unique (s : Data (Fin c)) (f : Equiv.Perm (Fin c))
    (hf : ∀ i j, f i ≤ f j ↔ leads s i j) : f = place s := by
  ext a
  change (f a).val = (earlier s a).card
  have h : (earlier s a).map f.toEmbedding = Finset.Iio (f a) := by
    ext b
    obtain ⟨i,rfl⟩ := f.surjective b
    simp [Finset.mem_map,← hf,not_le]
  simpa using (congrArg Finset.card h).symm

theorem flip_place (x : Data (Batch r c d)) (i : Fin r) (a : Fin c) :
    place (similarity (flipBatch true x) i) a.rev = (place (similarity x i) a).rev := by
  let f := (Fin.revPerm.trans (place (similarity x i))).trans Fin.revPerm
  have h : f = place (similarity (flipBatch true x) i) := by
    apply place_unique
    intro j k
    obtain ⟨j,rfl⟩ := Fin.revPerm.surjective j
    obtain ⟨k,rfl⟩ := Fin.revPerm.surjective k
    change (place _ j.rev.rev).rev ≤ (place _ k.rev.rev).rev ↔
      leads (similarity (flipBatch true x) i) j.rev k.rev
    simp [Fin.rev_le_rev,place_le,leads,flip_score,eq_comm]
  rw [← h]
  change (place _ a.rev.rev).rev = _
  rw [Fin.rev_rev]

def index (a : Fin c) : ℝ := ((a.val+1 : ℕ) : ℝ)
theorem index_inj {a j : Fin c} : index a = index j ↔ a = j := by
  simp [index,Fin.val_inj]

def ordering (hk : k ≤ c) (x : Data (Batch r c d)) (p : Fin r × Fin k) :=
  index ((place (similarity x p.1)).symm (p.2.castLE hk))

def Unordered (P : Data (Batch r c d) → Data Y) (k : ℕ) :=
  FiniteOutput P ∧ ∀ i : Fin r, ∀ a : Fin c, ∃ p : Data Y → Prop,
    ∀ x, p (P x) ↔ (place (similarity x i) a).val < k

theorem ordering_unordered (r d : ℕ) (hk : k ≤ c) :
    Unordered (ordering (r := r) (d := d) hk) k := by
  classical
  refine ⟨⟨Finset.univ.image (index (c := c)),fun _ _ =>
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,?_⟩
  intro i a
  refine ⟨fun v => ∃ j : Fin k, v (i,j) = index a,?_⟩
  intro x
  simp only [ordering,index_inj,Equiv.symm_apply_eq]
  exact ⟨fun ⟨j,hj⟩ => by rw [← hj]; exact j.isLt,fun h => ⟨⟨_,h⟩,rfl⟩⟩

theorem earlier_dummy (s : Data (Fin c)) (a : Fin c) (H : Finset (Fin c))
    (h : ∀ j ∈ H, s a < s j) :
    (place s a).val < H.card + 1 ↔ ∀ j ∉ H, leads s a j := by
  have hu : H ⊆ earlier s a := fun j hj =>
    mem_earlier.mpr (fun he => (h _ hj).not_ge he.1)
  change (earlier s a).card < _ ↔ _
  rw [Nat.lt_succ_iff]
  constructor
  · intro h j hj
    by_contra he
    exact hj ((Finset.eq_of_subset_of_card_le hu h).symm ▸ mem_earlier.mpr he)
  · intro ha
    apply Finset.card_le_card
    exact fun j hj => by_contra fun hn => mem_earlier.mp hj (ha j hn)

theorem target_small {P : Data (Batch r c d) → Data Y} (h : Unordered P (l+1)) :
    Target P l false := by
  refine ⟨h.1,?_⟩
  intro i a H hc _
  obtain ⟨p,hp⟩ := h.2 i a
  refine ⟨p,fun x hx => ?_⟩
  rw [show flipBatch false x = x by rfl,hp,← hc,earlier_dummy _ _ H hx]

theorem target_large {P : Data (Batch r c d) → Data Y} (h : Unordered P k)
    (hl : l + 1 + k = c) : Target P l true := by
  refine ⟨h.1,?_⟩
  intro i a H hc _
  obtain ⟨p,hp⟩ := h.2 i a.rev
  refine ⟨fun x => ¬p x,fun x hx => ?_⟩
  dsimp only
  rw [hp,flip_place,← earlier_dummy _ _ H hx,Fin.val_rev]
  omega

theorem target_ordering (r d : ℕ) (hk : k ≤ c) (hk' : 0 < k) :
    Target (ordering (r := r) (d := d) hk) 0 false := by
  refine ⟨(ordering_unordered r d hk).1,?_⟩
  intro i a H hc _
  refine ⟨fun v => v (i,⟨0,hk'⟩) = index a,fun x hx => ?_⟩
  rw [← earlier_dummy _ _ H hx,hc]
  simp only [flipBatch,Bool.false_eq_true,ite_false,ordering,index_inj,Equiv.symm_apply_eq,
    Fin.ext_iff,Fin.val_castLE]
  omega

end MatrixComplexity.BatchedTop1
