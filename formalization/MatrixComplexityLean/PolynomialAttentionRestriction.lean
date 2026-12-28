import MatrixComplexityLean.PolynomialAttentionInterpolation

/-! # Restricting a kernel evaluation to selected rows, keys and columns -/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention

open CircuitWork ArithmeticFormula Function

variable {I J L X : Type*} {N d s : ℕ}

def padPort (e : I ↪ J) (p : I → Formula X) (j : J) : Formula X :=
  Function.extend e p (fun _ => .scalar 0) j

@[simp] theorem padPort_image (e : I ↪ J) (p : I → Formula X) (i : I) :
    padPort e p (e i) = p i := e.injective.extend_apply _ _ _

theorem padPort_out (e : I ↪ J) (p : I → Formula X) {j : J} (h : j ∉ Set.range e) :
    padPort e p j = .scalar 0 :=
  Function.extend_apply' _ _ _ h

theorem padPort_zero (e : I ↪ J) (p : I → Formula X) (h : ∀ i, (p i).operations = 0)
    (j : J) : (padPort e p j).operations = 0 := by
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    rw [padPort_image, h]
  · rw [padPort_out e p hj]; rfl

theorem free_wires [Fintype I] [Fintype X] (p : I → Formula X) (h : ∀ i, (p i).operations = 0) :
    DF (fun x i => (p i).value x) 0 := by
  simpa only [h, Finset.sum_const_zero] using df_formula p

/-- All padding and specialization here uses only constants and aliases.
In particular the unused keys receive value zero, even for kernels with
a nonzero constant term. -/
theorem df_subreadout [Fintype I] [Fintype J] [Fintype L] [Fintype X] (p : ℝ → ℝ)
    (h : DF (readout N d p) s) (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N)
    (hl : Fintype.card L ≤ d) (q : I → L → Formula X) (k : J → L → Formula X)
    (hq : ∀ i l, (q i l).operations = 0) (hk : ∀ j l, (k j l).operations = 0) :
    DF (fun (x : Data X) i => ∑ j, p (∑ l, (q i l).value x * (k j l).value x)) s := by
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (β := Fin N) (by simpa using hi : Fintype.card I ≤ _)
  obtain ⟨a⟩ := Embedding.nonempty_of_card_le (β := Fin N) (by simpa using hj : Fintype.card J ≤ _)
  obtain ⟨b⟩ := Embedding.nonempty_of_card_le (β := Fin d) (by simpa using hl : Fintype.card L ≤ _)
  let Q := fun w : Rows N d => padPort e (fun i => padPort b (q i) w.2) w.1
  let K := fun w : Rows N d => padPort a (fun j => padPort b (k j) w.2) w.1
  let v := padPort a (fun _ => (Formula.scalar 1 : Formula X))
  let z := Sum.elim (Sum.elim Q K) v
  have hz : ∀ u, (z u).operations = 0 := by
    rintro ((w|w)|j)
    · exact padPort_zero _ _ (fun i => padPort_zero _ _ (hq i) _) _
    · exact padPort_zero _ _ (fun j => padPort_zero _ _ (hk j) _) _
    · exact padPort_zero a (fun _ => Formula.scalar 1) (fun _ => rfl) j
  have h' := ((free_wires z hz).thenDo h).view e
  rw [zero_add] at h'
  apply h'.congr
  intro x i
  let Z := fun u => (z u).value x
  change (∑ j, p (score Z (e i) j) * Z (vPort j)) = _
  symm
  apply Fintype.sum_of_injective a a.injective
  · intro j hmiss
    simp [Z, z, vPort, v, padPort_out a _ hmiss, Formula.value]
  · intro j
    have hv : Z (vPort (a j)) = 1 := by simp [Z, z, vPort, v, Formula.value]
    rw [hv, mul_one]
    apply congrArg p
    unfold score
    apply Fintype.sum_of_injective b b.injective
    · intro l hmiss
      simp [Z, z, qPort, Q, padPort_out b _ hmiss, Formula.value]
    · intro l
      simp [Z, z, qPort, kPort, Q, K]

end MatrixComplexity.ExactPolynomialAttention
