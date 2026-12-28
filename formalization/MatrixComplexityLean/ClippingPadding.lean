import MatrixComplexityLean.ClippingCosts

/-!
# Zero-padded input families for the marked entry

Feature and backpropagation columns can be embedded independently. The
distinguished row and column of the resulting gradient are sent to the
first position even for rectangular auxiliary matrices.
-/

noncomputable section

namespace MatrixComplexity.PerExampleGradientClipping

open CircuitWork Set
open scoped Matrix

variable {X I J K I' J' K' : Type}

def wire (f : Data X → ℝ) := ∃ p : X ⊕ ℝ, ∀ z, f z = Sum.elim z id p

theorem wire_read (i : X) : wire (fun z => z i) := ⟨.inl i,fun _ => rfl⟩
theorem wire_const (a : ℝ) : wire (fun _ : Data X => a) := ⟨.inr a,fun _ => rfl⟩

def pad (a : I ↪ I') (b : J ↪ J') (A : Matrix I J ℝ) : Matrix I' J' ℝ :=
  fun i j => Function.extend a (fun u => Function.extend b (A u) (fun _ => 0)) (fun _ _ => 0) i j

@[simp] theorem pad_at (a : I ↪ I') (b : J ↪ J') (A : Matrix I J ℝ) (i : I) (j : J) :
    pad a b A (a i) (b j) = A i j := by
  unfold pad
  rw [a.injective.extend_apply,b.injective.extend_apply]

theorem pad_missing_row (a : I ↪ I') (b : J ↪ J') (A : Matrix I J ℝ)
    {i : I'} (hi : i ∉ range a) (j : J') : pad a b A i j = 0 := by
  rw [pad,Function.extend_apply' _ _ _ hi]

theorem pad_missing_col (a : I ↪ I') (b : J ↪ J') (A : Matrix I J ℝ)
    (i : I') {j : J'} (hj : j ∉ range b) : pad a b A i j = 0 := by
  by_cases h : i ∈ range a
  · obtain ⟨i,rfl⟩ := h
    unfold pad
    rw [a.injective.extend_apply,Function.extend_apply' _ _ _ hj]
  · exact pad_missing_row a b A h j

theorem pad_wire (a : I ↪ I') (b : J ↪ J') {A : Data X → Matrix I J ℝ}
    (h : ∀ i j, wire (fun z => A z i j)) (i : I') (j : J') :
    wire (fun z => pad a b (A z) i j) := by
  by_cases hi : i ∈ range a
  · obtain ⟨i,rfl⟩ := hi
    by_cases hj : j ∈ range b
    · obtain ⟨j,rfl⟩ := hj; simpa using h i j
    · simp only [pad_missing_col _ _ _ _ hj]; exact wire_const _
  · simp only [pad_missing_row _ _ _ hi]; exact wire_const _

theorem pad_product [Fintype K] [Fintype K'] (e : K ↪ K') (a : I ↪ I') (b : J ↪ J')
    (A : Matrix K I ℝ) (B : Matrix K J ℝ) :
    (pad e a A)ᵀ * pad e b B = pad a b (Aᵀ * B) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  by_cases hi : i ∈ range a
  · obtain ⟨i,rfl⟩ := hi
    by_cases hj : j ∈ range b
    · obtain ⟨j,rfl⟩ := hj
      rw [pad_at,Matrix.mul_apply]
      symm
      apply Fintype.sum_of_injective e e.injective
      · intro k hk; simp [pad_missing_row _ _ _ hk]
      · intro k; simp
    · simp [pad_missing_col _ _ _ _ hj]
  · simp [pad_missing_row _ _ _ hi,pad_missing_col _ _ _ _ hi]

theorem pad_frobenius [Fintype I] [Fintype I'] [Fintype J] [Fintype J']
    (a : I ↪ I') (b : J ↪ J') (A : Matrix I J ℝ) :
    frobeniusSq (pad a b A) = frobeniusSq A := by
  symm
  unfold frobeniusSq
  apply Fintype.sum_of_injective a a.injective
  · intro i hi; simp [pad_missing_row _ _ _ hi]
  · intro i
    apply Fintype.sum_of_injective b b.injective
    · intro j hj; simp [pad_missing_col _ _ _ _ hj]
    · intro j; simp

variable {m T d s : ℕ} [NeZero d] [Fintype I] [Fintype J] [Fintype K]

theorem fixed_embedding (i : I) (h : Fintype.card I ≤ d) : ∃ a : I ↪ Fin d, a i = 0 := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le (β := Fin d) (by simpa using h : Fintype.card I ≤ _)
  exact ⟨a.trans (Equiv.swap (a i) 0).toEmbedding,Equiv.swap_apply_left _ _⟩

/-- Any smaller, strictly active, wire-only family gives an ordinary tree
over its own free input space without increasing cost. -/
theorem reduce_active (h : Solves (active m T d) (first m T d) s)
    (i : I) (j : J) (ht : Fintype.card K ≤ T) (hi : Fintype.card I ≤ d) (hj : Fintype.card J ≤ d)
    (A : Data X → Fin m → Matrix K I ℝ) (B : Data X → Fin m → Matrix K J ℝ)
    (ha : ∀ e k l, wire (fun z => A z e k l)) (hb : ∀ e k l, wire (fun z => B z e k l))
    (hg : ∀ z e, 1 < frobeniusSq ((A z e)ᵀ * B z e)) :
    Solves univ (fun z (_ : Unit) => (∑ e, clippedMatrix ((A z e)ᵀ * B z e)) i j) s := by
  obtain ⟨a,ha0⟩ := fixed_embedding i hi
  obtain ⟨b,hb0⟩ := fixed_embedding j hj
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le (β := Fin T) (by simpa using ht : Fintype.card K ≤ _)
  let pack (z : Data X) : Data (Input m T d) := Sum.elim
    (fun p => pad u a (A z p.1) p.2.1 p.2.2) (fun p => pad u b (B z p.1) p.2.1 p.2.2)
  have hpack (p : Input m T d) : wire (fun z => pack z p) := by
    rcases p with ⟨e,k,l⟩|⟨e,k,l⟩
    · exact pad_wire u a (A := fun z => A z e) (ha e) _ _
    · exact pad_wire u b (A := fun z => B z e) (hb e) _ _
  unfold wire at hpack
  choose p hp using hpack
  have he (z : Data X) : clippingInputAssembly p z = pack z := funext fun q => (hp q z).symm
  have hx (z : Data X) (e : Fin m) :
      grad (clippingInputAssembly p z) e = pad a b ((A z e)ᵀ * B z e) := by
    rw [he]
    exact pad_product u a b (A z e) (B z e)
  have hu : MapsTo (clippingInputAssembly p) univ (active m T d) := by
    intro z _ e
    rw [hx,pad_frobenius]
    exact hg z e
  apply (h.chart p hu).congr
  intro z _ _
  simp only [first,full,Matrix.sum_apply,hx,clippedMatrix,pad_frobenius,Matrix.smul_apply,
    show ∀ C : Matrix I J ℝ, pad a b C 0 0 = C i j from
      fun C => by simpa only [ha0,hb0] using pad_at a b C i j]

end MatrixComplexity.PerExampleGradientClipping
