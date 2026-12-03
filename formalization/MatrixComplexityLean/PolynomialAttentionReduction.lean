import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The tag selector and mixed derivative used in Exact Polynomial Attention,
Lemma 5.1 and Proposition 5.2. -/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention

open Polynomial
open scoped BigOperators

/-- Varying one value coordinate of a normalized weighted readout recovers
its denominator and numerator from the resulting scalar derivative. -/
theorem recover_normalized_numerator {I : Type*} [Fintype I] [DecidableEq I]
    (weights values : I → ℝ) (anchor : I)
    (hden : (∑ i : I, weights i) ≠ 0) (hanchor : weights anchor ≠ 0) :
    let den := ∑ i : I, weights i
    let num := ∑ i : I, weights i * values i
    let readout := fun t : ℝ =>
      (∑ i : I, weights i * (values i + if i = anchor then t else 0)) / den
    let recoveredDen := weights anchor / deriv readout 0
    recoveredDen = den ∧ readout 0 * recoveredDen = num := by
  classical
  dsimp
  let den := ∑ i : I, weights i
  let num := ∑ i : I, weights i * values i
  have hfun : (fun t : ℝ =>
      (∑ i : I, weights i * (values i + if i = anchor then t else 0)) /
        (∑ i : I, weights i)) = fun t => (num + t * weights anchor) / den := by
    funext t
    simp [num, den, mul_add, Finset.sum_add_distrib, mul_ite, Finset.sum_ite_eq', mul_comm]
  have hzero := congrFun hfun 0
  rw [hfun]
  have hderiv : deriv (fun t : ℝ => (num + t * weights anchor) / den) 0 =
      weights anchor / den := by
    simp
  rw [hderiv]
  have hcancel : weights anchor / (weights anchor / den) = den := by
    have hden' : den ≠ 0 := hden
    field_simp
  rw [hcancel]
  refine ⟨rfl, ?_⟩
  simpa [div_mul_cancel₀, show den ≠ 0 from hden] using
    congrArg (fun x : ℝ => x * den) hzero

/-- The degree-`k` falling factorial polynomial divided by `k!`. -/
def labelSelector (k : ℕ) : Polynomial ℝ :=
  C ((k.factorial : ℝ)⁻¹) * ∏ j ∈ Finset.range k, (X - C (j : ℝ))

theorem natDegree_labelSelector_le (k : ℕ) : (labelSelector k).natDegree ≤ k := by
  unfold labelSelector
  apply natDegree_mul_le.trans
  rw [natDegree_C, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc
    (∑ j ∈ Finset.range k, (X - C (j : ℝ)).natDegree) =
        ∑ _j ∈ Finset.range k, (1 : ℕ) :=
      Finset.sum_congr rfl (fun j _ => natDegree_X_sub_C (j : ℝ))
    _ ≤ k := by simp

theorem labelSelector_eval_nat_eq_zero {z k : ℕ} (hz : z < k) :
    (labelSelector k).eval (z : ℝ) = 0 := by
  have hprod : (∏ j ∈ Finset.range k, ((z : ℝ) - (j : ℝ))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hz) (sub_self _)
  simp [labelSelector, eval_prod, hprod]

@[simp] theorem labelSelector_eval_self (k : ℕ) :
    (labelSelector k).eval (k : ℝ) = 1 := by
  have hprod : (∏ j ∈ Finset.range k, ((k : ℝ) - (j : ℝ))) = (k.factorial : ℝ) := by
    rw [← Nat.descFactorial_self k, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact Finset.prod_congr rfl (fun j hj => (Nat.cast_sub (Finset.mem_range.mp hj).le).symm)
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero k)
  simp [labelSelector, eval_prod, hprod, hk]

/-- The polynomial selects equality of two labels represented by sets of size `k`. -/
theorem labelSelector_eval_inter {ι : Type*} [DecidableEq ι]
    (S T : Finset ι) {k : ℕ} (hS : S.card = k) (hT : T.card = k) :
    (labelSelector k).eval ((S ∩ T).card : ℝ) = if S = T then 1 else 0 := by
  by_cases h : S = T
  · subst T
    simp [hS]
  · have hlt : (S ∩ T).card < k := by
      have hle : (S ∩ T).card ≤ k :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq hS
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hs : S ∩ T = S :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hS.trans heq.symm).le
      have ht : S ∩ T = T :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hT.trans heq.symm).le
      exact h (hs.symm.trans ht)
    simp [h, labelSelector_eval_nat_eq_zero hlt]

/-- The selector labels exist whenever their number fits in the family of
size-`k` subsets of the available coordinates. -/
theorem exists_selectorLabels (G : Type*) [Fintype G] {D k : ℕ}
    (h : Fintype.card G ≤ D.choose k) :
    ∃ labels : G ↪ Finset (Fin D), ∀ g, (labels g).card = k := by
  let S := (Finset.univ : Finset (Fin D)).powersetCard k
  have hS : S.card = D.choose k := by simp [S, Finset.card_powersetCard]
  obtain ⟨labels, hrange⟩ := Function.Embedding.exists_of_card_le_finset
    (s := S) (h.trans_eq hS.symm)
  refine ⟨labels, fun g => ?_⟩
  exact (Finset.mem_powersetCard.mp (hrange ⟨g, rfl⟩)).2

private theorem hasDerivAt_eval_affine (h : Polynomial ℝ) (c a x : ℝ) :
    HasDerivAt (fun u : ℝ => h.eval (c + u * a))
      (h.derivative.eval (c + x * a) * a) x := by
  have ha : HasDerivAt (fun u : ℝ => c + u * a) a x := by
    simpa using (((hasDerivAt_id x).mul_const a).const_add c)
  exact (h.hasDerivAt (c + x * a)).comp x ha

/-- The mixed scalar derivative of one embedded score at the origin. -/
theorem hasDerivAt_innerDerivative (h : Polynomial ℝ) (c a b : ℝ) :
    HasDerivAt
      (fun w : ℝ => deriv (fun u : ℝ => h.eval (c + u * a + w * b)) 0)
      (h.derivative.derivative.eval c * a * b) 0 := by
  have hfirst (w : ℝ) :
      deriv (fun u : ℝ => h.eval (c + u * a + w * b)) 0 =
        h.derivative.eval (c + w * b) * a := by
    have heq : (fun u : ℝ => h.eval (c + u * a + w * b)) =
        fun u : ℝ => h.eval ((c + w * b) + u * a) := by
      funext u
      congr 1
      ring
    rw [heq]
    simpa using (hasDerivAt_eval_affine h (c + w * b) a 0).deriv
  simp_rw [hfirst]
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    (hasDerivAt_eval_affine h.derivative c b 0).mul_const a

/-- The mixed derivative of a sum of embedded scores. -/
theorem mixedDerivative_sum {I : Type*} [Fintype I]
    (h : Polynomial ℝ) (c a b : I → ℝ) :
    deriv (fun w : ℝ => deriv (fun u : ℝ =>
      ∑ i : I, h.eval (c i + u * a i + w * b i)) 0) 0 =
      ∑ i : I, h.derivative.derivative.eval (c i) * a i * b i := by
  classical
  have hfirst (w : ℝ) :
      deriv (fun u : ℝ => ∑ i : I, h.eval (c i + u * a i + w * b i)) 0 =
        ∑ i : I, deriv (fun u : ℝ => h.eval (c i + u * a i + w * b i)) 0 := by
    apply deriv_fun_sum
    intro i _
    have heq : (fun u : ℝ => h.eval (c i + u * a i + w * b i)) =
        fun u : ℝ => h.eval ((c i + w * b i) + u * a i) := by
      funext u
      congr 1
      ring
    rw [heq]
    exact (hasDerivAt_eval_affine h (c i + w * b i) (a i) 0).differentiableAt
  simp_rw [hfirst]
  exact (HasDerivAt.fun_sum fun i _ =>
    hasDerivAt_innerDerivative h (c i) (a i) (b i)).deriv

/-- The inner product of two set indicators is their intersection size. -/
theorem label_dot {ι : Type*} [Fintype ι] [DecidableEq ι] (S T : Finset ι) :
    (∑ i : ι, (if i ∈ S then (1 : ℝ) else 0) * (if i ∈ T then 1 else 0)) =
      ((S ∩ T).card : ℝ) := by
  classical
  have hs : (Finset.univ.filter fun i : ι => i ∈ S ∩ T) = S ∩ T := by
    ext i
    simp
  calc
    _ = ∑ i : ι, if i ∈ S ∩ T then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]
    _ = _ := by
      rw [← Finset.sum_filter, hs]
      simp

/-- The selected query row consists of the group label, a coordinate vector,
and the test row for its independent matrix product. -/
def selectorQuery {ι : Type*} [DecidableEq ι] {m : ℕ}
    (label : Finset ι) (i : Fin m) (Y : Fin m → ℝ) : ι ⊕ (Fin m ⊕ Fin m) → ℝ :=
  Sum.elim (fun t => if t ∈ label then 1 else 0)
    (Sum.elim (fun a => if a = i then 1 else 0) Y)

/-- The selected key row consists of the group label and the two input blocks
scaled by the auxiliary variables. -/
def selectorKey {ι : Type*} [DecidableEq ι] {m : ℕ}
    (label : Finset ι) (A B : Fin m → ℝ) (u w : ℝ) : ι ⊕ (Fin m ⊕ Fin m) → ℝ :=
  Sum.elim (fun t => if t ∈ label then 1 else 0)
    (Sum.elim (fun a => u * A a) (fun b => w * B b))

theorem selector_dot {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (S T : Finset ι) (i : Fin m) (A B Y : Fin m → ℝ) (u w : ℝ) :
    (∑ t, selectorQuery S i Y t * selectorKey T A B u w t) =
      ((S ∩ T).card : ℝ) + u * A i + w * (∑ b : Fin m, Y b * B b) := by
  simp only [Fintype.sum_sum_type, selectorQuery, selectorKey, Sum.elim_inl, Sum.elim_inr]
  rw [label_dot]
  have ha : (∑ a : Fin m, (if a = i then (1 : ℝ) else 0) * (u * A a)) = u * A i := by
    simp [ite_mul, Finset.sum_ite_eq']
  have hb : (∑ b : Fin m, Y b * (w * B b)) = w * (∑ b : Fin m, Y b * B b) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [ha, hb, add_assoc]

/-- Integrate each monomial twice, with zero integration constants. -/
def twiceAntiderivative (p : Polynomial ℝ) : Polynomial ℝ :=
  p.sum fun n a => monomial (n + 2) (a / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)))

theorem natDegree_twiceAntiderivative_le (p : Polynomial ℝ) :
    (twiceAntiderivative p).natDegree ≤ p.natDegree + 2 := by
  unfold twiceAntiderivative Polynomial.sum
  apply natDegree_sum_le_of_forall_le
  intro n hn
  exact (natDegree_monomial_le _).trans
    (Nat.add_le_add_right (le_natDegree_of_ne_zero (mem_support_iff.mp hn)) 2)

@[simp] theorem derivative_derivative_twiceAntiderivative (p : Polynomial ℝ) :
    (twiceAntiderivative p).derivative.derivative = p := by
  calc
    (twiceAntiderivative p).derivative.derivative =
        p.sum (fun n a => monomial n a) := by
      unfold twiceAntiderivative Polynomial.sum
      simp only [derivative_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [show n + 2 = n + 1 + 1 from rfl, derivative_monomial_succ,
        derivative_monomial_succ]
      congr 1
      have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
      have h₂ : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      push_cast
      field_simp
    _ = p := sum_monomial_eq p

/-- The sum of the selected outputs, with the two key blocks scaled by `u` and `w`. -/
def selectorReadout {ι G : Type*} [DecidableEq ι] [Fintype G] {m n : ℕ}
    (k : ℕ) (labels : G → Finset ι) (A : G → Fin m → Fin n → ℝ)
    (B : G → Fin n → Fin m → ℝ) (Y : G → Fin m → Fin m → ℝ)
    (u w : ℝ) : ℝ :=
  ∑ g : G, ∑ h : G, ∑ i : Fin m, ∑ j : Fin n,
    (twiceAntiderivative (labelSelector k)).eval
      (((labels g ∩ labels h).card : ℝ) + u * A h i j +
        w * (∑ b : Fin m, Y g i b * B h j b))

/-- The scalar readout in the reduction is the sum of the unnormalized
polynomial attention outputs on the selected query and key rows. -/
theorem selectorReadout_eq_kernel_sum {ι G : Type*} [DecidableEq ι] [Fintype ι]
    [Fintype G] {m n : ℕ} (k : ℕ) (labels : G → Finset ι)
    (A : G → Fin m → Fin n → ℝ) (B : G → Fin n → Fin m → ℝ)
    (Y : G → Fin m → Fin m → ℝ) (u w : ℝ) :
    selectorReadout k labels A B Y u w =
      ∑ g : G, ∑ i : Fin m, ∑ h : G, ∑ j : Fin n,
        (twiceAntiderivative (labelSelector k)).eval
          (∑ t, selectorQuery (labels g) i (Y g i) t *
            selectorKey (labels h) (fun a => A h a j) (B h j) u w t) := by
  simp only [selectorReadout, selector_dot]
  apply Finset.sum_congr rfl
  intro g _
  exact Finset.sum_comm

/-- The mixed derivative of the selected readout is the pairing of the
independent matrix products with the test matrices `Y`. -/
theorem selectorReadout_mixedDerivative {ι G : Type*} [DecidableEq ι]
    [Fintype G] [DecidableEq G] {m n k : ℕ}
    (labels : G → Finset ι) (hlabels : Function.Injective labels)
    (hcard : ∀ g, (labels g).card = k) (A : G → Fin m → Fin n → ℝ)
    (B : G → Fin n → Fin m → ℝ) (Y : G → Fin m → Fin m → ℝ) :
    deriv (fun w : ℝ => deriv (fun u : ℝ => selectorReadout k labels A B Y u w) 0) 0 =
      ∑ g : G, ∑ i : Fin m, ∑ j : Fin n,
        A g i j * (∑ b : Fin m, Y g i b * B g j b) := by
  classical
  let I := G × G × Fin m × Fin n
  have hextract := mixedDerivative_sum (I := I) (twiceAntiderivative (labelSelector k))
    (fun t => ((labels t.1 ∩ labels t.2.1).card : ℝ))
    (fun t => A t.2.1 t.2.2.1 t.2.2.2)
    (fun t => ∑ b : Fin m, Y t.1 t.2.2.1 b * B t.2.1 t.2.2.2 b)
  simp only [I, Fintype.sum_prod_type, derivative_derivative_twiceAntiderivative] at hextract
  unfold selectorReadout
  rw [hextract]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_eq_single g]
  · simp [hcard]
  · intro h _ hne
    have hneLabel : labels g ≠ labels h := fun heq => hne (hlabels heq).symm
    simp [labelSelector_eval_inter, hcard, hneLabel]
  · simp

/-- The independent products can be read using the coefficients of the test matrices. -/
theorem selectorReadout_productPairing {ι G : Type*} [DecidableEq ι]
    [Fintype G] [DecidableEq G] {m n k : ℕ}
    (labels : G → Finset ι) (hlabels : Function.Injective labels)
    (hcard : ∀ g, (labels g).card = k) (A : G → Fin m → Fin n → ℝ)
    (B : G → Fin n → Fin m → ℝ) (Y : G → Fin m → Fin m → ℝ) :
    deriv (fun w : ℝ => deriv (fun u : ℝ => selectorReadout k labels A B Y u w) 0) 0 =
      ∑ g : G, ∑ i : Fin m, ∑ b : Fin m, Y g i b * (∑ j : Fin n, A g i j * B g j b) := by
  rw [selectorReadout_mixedDerivative labels hlabels hcard]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro j _
  ring

end MatrixComplexity.ExactPolynomialAttention
