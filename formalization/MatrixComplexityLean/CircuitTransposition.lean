import MatrixComplexityLean.CircuitGradientWork

/-!
# Transposing a family of polynomial linear maps

The entries of the matrix may themselves depend on the independent input
coordinates. Differentiate a scalar pairing only in the vector being mapped.
-/

noncomputable section

namespace MatrixComplexity.CircuitWork

open Set ArithmeticFormula ExactPolynomialAttention.JetCircuit

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {s D : ℕ}

def applyMatrix (A : Data I → J → K → ℝ) (z : Data (I ⊕ K)) (j : J) :=
  ∑ k, A (z ∘ Sum.inl) j k * z (.inr k)

def transposeFactor (D : ℕ) := 6 + jetCost (D+1) * (2*(5*13+3)+6) + 6*(D+2)

theorem gradCost_scale {n m a b c : ℕ} (hn : n ≤ a*s) (hm : m ≤ b*s)
    {w : ℕ} (hw : w ≤ c*s) (hs : 1 ≤ s) (D : ℕ) :
    gradCost D n m w ≤ (a + jetCost D * (2*(5*c+3)+b) + b*(D+1))*s := by
  unfold gradCost
  have hw' : 2*(5*w+3)+m ≤ (2*(5*c+3)+b)*s := by nlinarith
  exact (Nat.add_le_add (Nat.add_le_add hn (Nat.mul_le_mul_left _ hw'))
    (Nat.mul_le_mul_right _ hm)).trans_eq (by ring)

theorem transpose_df (A : Data I → J → K → ℝ)
    (h : DF (applyMatrix A) s)
    (hd : ∀ (j : J) (k : K), LineDegree (fun z => A z j k) D)
    (hn : Fintype.card I + Fintype.card K + Fintype.card J ≤ 6*s) (hs : 1 ≤ s) :
    DF (applyMatrix (fun z k j => A z j k)) (transposeFactor D * s) := by
  classical
  let X := (I ⊕ K) ⊕ J
  let F (z : Data X) := ∑ j, applyMatrix A (z ∘ Sum.inl) j * z (.inr j)
  let G (z : Data X) (k : K) := ∑ j, A (fun i => z (.inl (.inl i))) j k * z (.inr j)
  have hF : DF (fun z (_ : Unit) => F z) (s+2*Fintype.card J) := by
    have H := ((read true univ (@Sum.inl (I ⊕ K) J)).thenDo h).keepInputs
    have h' := H.thenDo (df_dot (fun (_ : Unit) (j : J) => Sum.inr j)
      (fun _ j => Sum.inl (Sum.inr j)))
    rw [zero_add,Fintype.card_unit,one_mul,Nat.mul_comm (Fintype.card J)] at h'
    exact h'
  let port : K → X := fun k => .inl (.inr k)
  have hder (z : Data X) (k : K) :
      HasDerivAt (fun t => F (axis z (port k) t)) (G z k) 0 := by
    have e (t : ℝ) : F (axis z (port k) t) = F z + t * G z k := by
      unfold F G
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have e1 : (axis z (port k) t ∘ Sum.inl) ∘ Sum.inl = fun i => z (.inl (.inl i)) := by
        funext i; simp [axis,port,Pi.single_apply,X]
      have e2 : applyMatrix A (axis z (port k) t ∘ Sum.inl) j =
          applyMatrix A (z ∘ Sum.inl) j + t*A (fun i => z (.inl (.inl i))) j k := by
        unfold applyMatrix
        rw [e1]
        simp [axis,port,Pi.single_apply,mul_add,Finset.sum_add_distrib,Function.comp_def,
          mul_ite,ite_mul,X]
        <;> ring
      rw [e2]
      simp [axis,port,Pi.single_apply]
      ring
    simp only [e]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (G z k)).const_add (F z))
  have hdG (k : K) : LineDegree (fun z => G z k) (D+1) := by
    apply LineDegree.total Finset.univ
      (fun j (z : Data X) => A (fun i => z (.inl (.inl i))) j k * z (.inr j))
    intro j _
    apply LineDegree.mul _ (LineDegree.coord _)
    intro b x
    exact hd j k (fun i => b (.inl (.inl i))) (fun i => x (.inl (.inl i)))
  have hG := df_polynomial_gradient hF port hder hdG
  let p : X → Formula (I ⊕ J) :=
    Sum.elim (Sum.elim (fun i => .read (.inl i)) (fun _ => .scalar 0)) (fun j => .read (.inr j))
  have hp : ∀ i, (p i).operations = 0 := by rintro ((i|k)|j) <;> rfl
  have hh := df_formula p
  simp only [hp,Finset.sum_const_zero] at hh
  have h' := hh.thenDo hG
  rw [zero_add] at h'
  apply h'.mono
  apply gradCost_scale (a := 6) (b := 6) (c := 13) _ _ _ hs
  · simpa [X] using hn
  · omega
  · omega

end MatrixComplexity.CircuitWork
