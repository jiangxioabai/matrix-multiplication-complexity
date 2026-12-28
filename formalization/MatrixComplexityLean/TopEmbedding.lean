import MatrixComplexityLean.TopOrthant
import MatrixComplexityLean.DeltaBlockBatching

/-! # Labels, signed padding and independent multiplication tensors -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


variable {g m n b r c d l : ℕ} {F R C V : Type} [Fintype F]

abbrev Entries (g m n : ℕ) := Fin g × Fin m × Fin n
abbrev Factors (g m b n : ℕ) := Entries g m b ⊕ Entries g b n
abbrev Products (g m b n : ℕ) := Factors g m b n ⊕ Entries g m n

def products (g m b n : ℕ) :
    Tensor (Entries g m b) (Entries g b n) (Entries g m n) :=
  fun a => DeltaRule.independentCopies DeltaRule.rectangularCoefficients a.1 a.2.1 a.2.2

theorem products_apply (x : Data (Factors g m b n)) (t : Fin g) (i : Fin m) (j : Fin n) :
    joinedValue (products g m b n) x (t,i,j) =
      ∑ k, x (.inl (t,i,k)) * x (.inr (t,k,j)) := by
  simp [joinedValue,bilinearValue,products,DeltaRule.independentCopies,
    DeltaRule.rectangularCoefficients,Fintype.sum_prod_type,ite_mul,ite_and]

def Wire.flip : Wire V → Wire V
  | .fixed c => .fixed (-c)
  | .take a => .neg a
  | .neg a => .take a

@[simp] theorem Wire.read_flip (x : Data V) (w : Wire V) :
    Wire.read x w.flip = -Wire.read x w := by
  cases w <;> simp [flip,read]

def flipBatch (rev : Bool) (x : Data (Batch r c d)) : Data (Batch r c d) :=
  if rev then Sum.elim (fun i => -x (.inl i)) (fun j => x (.inr (Fin.rev j.1,j.2))) else x

def flipWires (rev : Bool) (w : Batch r c d → Wire V) : Batch r c d → Wire V :=
  if rev then Sum.elim (fun i => (w (.inl i)).flip)
    (fun j => w (.inr (Fin.rev j.1,j.2))) else w

theorem flip_encode (rev : Bool) (w : Batch r c d → Wire (A ⊕ L)) (u : Data A) (z : Data L) :
    Wire.encode (flipWires rev w) u z = flipBatch rev (Wire.encode w u z) := by
  funext i
  cases i <;> cases rev <;> simp [Wire.encode,flipBatch,flipWires]

theorem flip_score (x : Data (Batch r c d)) (i : Fin r) (j : Fin c) :
    similarity (flipBatch true x) i (Fin.rev j) = -similarity x i j := by
  simp [similarity,flipBatch,Finset.sum_neg_distrib]

def leads (s : Data (Fin c)) (a j : Fin c) :=
  s j ≤ s a ∧ (s j = s a → a ≤ j)

/-- The decoder is allowed to inspect the whole finite tuple, even when
each individual entry is returned in a register. -/
def Target (F : Data (Batch r c d) → Data Y) (l : ℕ) (rev : Bool) : Prop :=
  FiniteOutput F ∧ ∀ i : Fin r, ∀ a : Fin c, ∀ H : Finset (Fin c), H.card = l → a ∉ H →
    ∃ p : Data Y → Prop, ∀ x : Data (Batch r c d),
      (∀ j ∈ H, similarity x i a < similarity x i j) →
        (p (F (flipBatch rev x)) ↔ ∀ j ∉ H, leads (similarity x i) a j)

theorem target_predict (r c d : ℕ) [NeZero c] :
    Target (predict (r := r) (c := c) (d := d)) 0 false := by
  refine ⟨predict_finite r c d,?_⟩
  intro i a H hc _
  subst_vars
  rw [Finset.card_eq_zero.mp hc]
  exact ⟨fun v => v i = ((a.val + 1 : ℕ) : ℝ), fun x _ => by
    simpa [flipBatch,IsFirstMax,leads] using predict_iff x i a⟩

def padding (e : R ↪ Fin r) (k : F ↪ Fin d) (q : R → F → Wire V) (i : Fin r × Fin d) :=
  Function.extend e (fun j => Function.extend k (q j) (fun _ => Wire.fixed 0))
    (fun _ _ => Wire.fixed 0) i.1 i.2

def layout (e : R ↪ Fin r) (h : C ↪ Fin c) (k : F ↪ Fin d)
    (q : R → F → Wire V) (w : C → F → Wire V) :=
  Sum.elim (padding e k q) (padding h k w)

def packed (e : R ↪ Fin r) (h : C ↪ Fin c) (k : F ↪ Fin d)
    (q : R → F → Wire V) (w : C → F → Wire V) (x : Data V) : Data (Batch r c d) :=
  fun i => Wire.read x (layout e h k q w i)

theorem packed_score (e : R ↪ Fin r) (h : C ↪ Fin c) (k : F ↪ Fin d)
    (q : R → F → Wire V) (w : C → F → Wire V) (x : Data V) (i : R) (j : C) :
    similarity (packed e h k q w x) (e i) (h j) =
      ∑ a, Wire.read x (q i a) * Wire.read x (w j a) := by
  symm
  apply Fintype.sum_of_injective k k.injective
  · intro a ha
    simp only [packed,layout,Sum.elim_inl,padding,e.injective.extend_apply,
      Function.extend_apply' _ _ _ ha,Wire.read,zero_mul]
  · intro a
    simp only [packed,layout,Sum.elim_inl,Sum.elim_inr,padding,
      e.injective.extend_apply,h.injective.extend_apply,k.injective.extend_apply]

theorem packed_zero (e : R ↪ Fin r) (h : C ↪ Fin c) (k : F ↪ Fin d)
    (q : R → F → Wire V) (w : C → F → Wire V) (x : Data V) (i : Fin r) (j : Fin c)
    (hj : j ∉ range h) :
    similarity (packed e h k q w x) i j = 0 := by
  simp [similarity,packed,layout,padding,Function.extend_apply' _ _ _ hj,Wire.read]

theorem labels [Fintype C] (hc : g + Fintype.card C ≤ c) :
    ∃ h : (Fin g ⊕ C) ↪ Fin c, ∀ t : Fin g, (h (.inl t)).val = t.val := by
  let a := (Equiv.sumCongr (Equiv.refl (Fin g)) (Fintype.equivFin C)).trans finSumFinEquiv
  exact ⟨a.toEmbedding.trans (Fin.castLEEmb hc), fun _ => rfl⟩

theorem after_anchor (h : (Fin g ⊕ C) ↪ Fin c) (hh : ∀ t, (h (.inl t)).val = t.val)
    (t : Fin g) (j : Fin c) (hj : ∀ v, j ≠ h (.inl v)) : h (.inl t) ≤ j := by
  by_contra! hf
  have hv : j.val < g := (Fin.lt_iff_val_lt_val.mp hf).trans (by rw [hh]; exact t.isLt)
  apply hj ⟨j.val,hv⟩
  exact Fin.ext (hh ⟨j.val,hv⟩).symm

end MatrixComplexity.BatchedTop1
