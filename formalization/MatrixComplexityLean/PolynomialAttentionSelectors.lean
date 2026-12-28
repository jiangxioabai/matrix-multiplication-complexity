import MatrixComplexityLean.PolynomialAttentionRestriction
import MatrixComplexityLean.CircuitGradientRank
import MatrixComplexityLean.CoefficientAsymptoticSum

/-!
# One attention call for many independent products

Rows and keys are first selected by free wires. The test matrix is a
genuine variable block, then set to zero only in the derivative. A second
evaluation at zero test removes the constant in that block so that the
reverse seed is one.
-/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention.Selectors

open CircuitWork ArithmeticFormula BilinearAlgorithms DeltaRule
open MatrixProductVerification.AnalyticRank

abbrev Variables (h m n : ℕ) := BatchLeft h m n ⊕ BatchRight h n m ⊕ BatchOutput h m m
abbrev Cell (h m n : ℕ) := (Fin h × Fin m) × (Fin h × Fin n)
abbrev Width (D m : ℕ) := Fin D ⊕ Fin m ⊕ Fin m

variable {N d r h m n D k s : ℕ}

def offset (labels : Fin h → Finset (Fin D)) (p : Cell h m n) : ℝ :=
  ((labels p.1.1 ∩ labels p.2.1).card : ℝ)

def atCell (labels : Fin h → Finset (Fin D)) (z : Data (Variables h m n)) (p : Cell h m n) : ℝ :=
  offset labels p + z (.inl (p.2.1, p.1.2, p.2.2)) +
    ∑ b, z (.inr (.inr (p.1.1,p.1.2,b))) * z (.inr (.inl (p.2.1,p.2.2,b)))

def full (labels : Fin h → Finset (Fin D)) (f : Polynomial ℝ) (z : Data (Variables h m n)) :=
  ∑ p : Cell h m n, f.eval (atCell labels z p)

def reset (z : Data (Variables h m n)) : Data (Variables h m n) :=
  Sum.elim (fun i => z (.inl i)) (Sum.elim (fun j => z (.inr (.inl j))) (fun _ => 0))

def centered (labels : Fin h → Finset (Fin D)) (f : Polynomial ℝ) (z : Data (Variables h m n)) :=
  full labels f z - full labels f (reset z)

private def q (labels : Fin h → Finset (Fin D)) (i : Fin h × Fin m) :
    Width D m → Formula (Variables h m n) :=
  Sum.elim (fun t => .scalar (if t ∈ labels i.1 then 1 else 0))
    (Sum.elim (fun a => .scalar (if a = i.2 then 1 else 0))
      (fun b => .read (.inr (.inr (i.1,i.2,b)))))

private def key (labels : Fin h → Finset (Fin D)) (j : Fin h × Fin n) :
    Width D m → Formula (Variables h m n) :=
  Sum.elim (fun t => .scalar (if t ∈ labels j.1 then 1 else 0))
    (Sum.elim (fun a => .read (.inl (j.1,a,j.2))) (fun b => .read (.inr (.inl (j.1,j.2,b)))))

private theorem score_eq (labels : Fin h → Finset (Fin D)) (i : Fin h × Fin m) (j : Fin h × Fin n)
    (z : Data (Variables h m n)) :
    (∑ u, (q labels i u).value z * (key labels j u).value z) = atCell labels z (i,j) := by
  let A := fun a => z (.inl (j.1,a,j.2))
  let B := fun b => z (.inr (.inl (j.1,j.2,b)))
  let Y := fun b => z (.inr (.inr (i.1,i.2,b)))
  have hq : (fun u => (q labels i u).value z) = selectorQuery (labels i.1) i.2 Y := by
    funext u
    rcases u with t | (a|b) <;> rfl
  have hk : (fun u => (key labels j u).value z) = selectorKey (labels j.1) A B 1 1 := by
    funext u
    rcases u with t | (a|b) <;> simp [selectorKey, A, B, key, Formula.value]
  have he := selector_dot (labels i.1) (labels j.1) i.2 A B Y 1 1
  rw [← hq, ← hk] at he
  simpa only [one_mul] using! he

theorem full_df (labels : Fin h → Finset (Fin D)) (f : Polynomial ℝ)
    (hi : h*m ≤ N) (hj : h*n ≤ N) (hw : D+2*m ≤ d)
    (hp : DF (readout N d (fun x => f.eval x)) s) :
    DF (fun z : Data (Variables h m n) => fun _ : Unit => full labels f z) (s+h*m) := by
  have hc := df_subreadout _ hp (I := Fin h × Fin m) (J := Fin h × Fin n)
    (L := Width D m) (X := Variables h m n)
    (by simpa using hi) (by simpa using hj) (by simpa [Width, two_mul] using hw)
    (q labels) (key labels)
    (by rintro i (u|u|u) <;> rfl) (by rintro i (u|u|u) <;> rfl)
  have hh := hc.thenDo (df_total (fun (_ : Unit) (i : Fin h × Fin m) => i))
  simp only [Fintype.card_unit, one_mul, Fintype.card_prod, Fintype.card_fin] at hh
  apply hh.congr
  intro z _
  simp only [full, Cell, Fintype.sum_prod_type, score_eq]

theorem centered_df (labels : Fin h → Finset (Fin D)) (f : Polynomial ℝ)
    (hi : h*m ≤ N) (hj : h*n ≤ N) (hw : D+2*m ≤ d)
    (hp : DF (readout N d (fun x => f.eval x)) s) :
    DF (fun z : Data (Variables h m n) => fun _ : Unit => centered labels f z)
      (2*(s+h*m)+1) := by
  let P : Variables h m n → Formula (Variables h m n) :=
    Sum.elim (fun i => .read (.inl i))
      (Sum.elim (fun j => .read (.inr (.inl j))) (fun _ => .scalar 0))
  have hr : DF (reset (h := h) (m := m) (n := n)) 0 := by
    apply (free_wires P (by rintro (i|i|i) <;> rfl)).congr
    rintro z (i|i|i) <;> rfl
  have hh := full_df labels f hi hj hw hp
  have hf := (hh.pair (hr.thenDo hh)).thenDo
    (df_op .sub (Sum.inl : Unit → Unit ⊕ Unit) Sum.inr)
  simpa only [Fintype.card_unit, zero_add, two_mul] using! hf

end MatrixComplexity.ExactPolynomialAttention.Selectors
