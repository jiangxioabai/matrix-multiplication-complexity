import MatrixComplexityLean.PolynomialAttentionComparison
import MatrixComplexityLean.PolynomialKernelFeatures
import MatrixComplexityLean.CyclicProductGrowth

/-!
# Balanced tensor features and division-free moment circuits

No feature is read as an independent input. Each of its indexed
monomials is formed from a row, with one multiplication per factor.
An inner product of two key-feature blocks is followed by a rotated
matrix product and a contraction of each query row.
-/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention

open CircuitWork ArithmeticFormula PolynomialKernelFeatures

variable {N d k l σ M w : ℕ}

abbrev Tuples (d k : ℕ) := Fin k → Fin d

private def productWires {I : Type} : (k : ℕ) → (Fin k → I) → Formula I
  | 0, _ => .scalar 1
  | k+1, f => .binary .mul (.read (f 0)) (productWires k (fun i => f i.succ))

private theorem productWires_spec {I : Type} (k : ℕ) (p : Fin k → I) (x : Data I) :
    (productWires k p).value x = ∏ i, x (p i) ∧ (productWires k p).operations = k := by
  induction k with
  | zero => simp [productWires, Formula.value, Formula.operations]
  | succ k ih =>
    obtain ⟨h1,h2⟩ := ih (fun i => p i.succ)
    simp [productWires, Formula.value, Formula.operations, Operation.value, Fin.prod_univ_succ,h1,h2]

def feature (p : Fin N → Fin d → Inputs N d) (k : ℕ) (z : Data (Inputs N d))
    (q : Fin N × Tuples d k) := tensorPowerFeature (fun u => z (p q.1 u)) q.2

def weightedKey (k : ℕ) (z : Data (Inputs N d)) (q : Fin N × Tuples d k) :=
  feature kPort k z q * z (vPort q.1)

theorem df_feature (p : Fin N → Fin d → Inputs N d) (k : ℕ) :
    DF (feature p k) ((N*d^k)*k) := by
  have hc : Fintype.card (Fin N × Tuples d k) = N*d^k := by simp [Tuples]
  rw [← hc]
  exact df_formula_bound (fun q => productWires k (fun i => p q.1 (q.2 i)))
    (fun x q => (productWires_spec _ _ _).1) (fun q => (productWires_spec _ _ 0).2.le)

theorem df_weightedKey (N d k : ℕ) :
    DF (weightedKey (N := N) (d := d) k) ((N*d^k)*(k+1)) := by
  have hc : Fintype.card (Fin N × Tuples d k) = N*d^k := by simp [Tuples]
  rw [← hc]
  apply df_formula_bound (fun q => Formula.binary .mul
    (productWires k (fun i => kPort q.1 (q.2 i))) (.read (vPort q.1)))
  · intro x q
    exact congrArg (· * x (vPort q.1)) (productWires_spec _ _ _).1
  · intro q
    simp only [Formula.operations, (productWires_spec _ _ 0).2, zero_add, add_zero, le_refl]

def moment (k : ℕ) (z : Data (Inputs N d)) (i : Fin N) :=
  ∑ j, score z i j ^ k * z (vPort j)

theorem moment_eq (k l : ℕ) (z : Data (Inputs N d)) (i : Fin N) :
    moment (k+l) z i =
      ∑ b : Tuples d l,
        (∑ a : Tuples d k, feature qPort k z (i,a) *
          (∑ j, feature kPort k z (j,a) * weightedKey l z (j,b))) *
        feature qPort l z (i,b) := by
  have hdot (s : ℕ) (j : Fin N) :
      score z i j ^ s = ∑ a, feature qPort s z (i,a) * feature kPort s z (j,a) :=
    polynomial_kernel_feature_identity (fun u => z (qPort i u)) (fun u => z (kPort j u))
  simp only [moment, pow_add]
  simp only [hdot, weightedKey, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2
    ext
    rw [Finset.sum_comm]

  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro j _
  ring

def momentWork (N M σ w : ℕ) := 2*w + N*M*(4*σ+3)

theorem df_moment (hd : 1 ≤ d) (hk : k ≤ σ) (hl : l ≤ σ)
    (hM : d^σ ≤ M) (hw : Cyclic M N w) :
    DF (moment (N := N) (d := d) (k+l)) (momentWork N M σ w) := by
  have h1 : d^k ≤ M := (Nat.pow_le_pow_right hd hk).trans hM
  have h2 : d^l ≤ M := (Nat.pow_le_pow_right hd hl).trans hM
  have hK : Fintype.card (Tuples d k) ≤ M := by simpa [Tuples] using h1
  have hL : Fintype.card (Tuples d l) ≤ M := by simpa [Tuples] using h2
  have hN : Fintype.card (Fin N) ≤ N := by simp
  have hA := (df_feature (kPort (N := N) (d := d)) k).pair (df_weightedKey N d l)
  have hB := hw.1.call hK hN hL hA (fun a j => .inl (j,a)) (fun j b => .inr (j,b))
  have hC := (df_feature qPort k).pair hB
  have hD := hw.2.1.call hN hK hL hC (fun i a => .inl (i,a)) (fun a b => .inr (a,b))
  have hE := (hD.pair (df_feature qPort l)).thenDo
    (df_dot (fun i b => Sum.inl (i,b)) (fun i b => Sum.inr (i,b)))
  apply (hE.congr (f' := moment (k+l)) (fun z i => (moment_eq k l z i).symm)).mono
  simp only [Fintype.card_fin, Tuples, Fintype.card_fun]
  have hu := Nat.mul_le_mul_left N h1
  have hv := Nat.mul_le_mul_left N h2
  unfold momentWork
  nlinarith [Nat.mul_le_mul hu hk, Nat.mul_le_mul hv hl]

def scoreWork (N d r : ℕ) := cyclicWork N d + (N*N) * taylorCost r + N*(N*2)

theorem df_scores (N d r : ℕ) : DF (numerator N d r) (scoreWork N d r) := by
  have h := (cyclicWork_spec N d).1.call (I := Fin N) (J := Fin d) (K := Fin N)
    (by simp) (by simp) (by simp) (read true Set.univ (id : Inputs N d → Inputs N d))
    qPort (fun u j => kPort j u)
  rw [zero_add] at h
  exact numerator_of_scores _ h

def featureWork (N M σ w : ℕ) := (2*σ+1)*momentWork N M σ w + N*((2*σ+1)*2)

theorem df_features (hd : 1 ≤ d) (hM : d^σ ≤ M) (hw : Cyclic M N w) :
    DF (numerator N d (2*σ)) (featureWork N M σ w) := by
  have hh (j : Fin (2*σ+1)) :
      DF (moment (N := N) (d := d) j.val) (momentWork N M σ w) := by
    have h := df_moment (k := min σ j.val) (l := j.val - min σ j.val)
      hd (by omega) (by omega) hM hw
    rwa [Nat.add_sub_of_le (min_le_right _ _)] at h
  have hp := df_parallel _ hh
  let p := fun i : Fin N => Formula.total (fun t : Fin (2*σ+1) =>
    Formula.binary .mul (.scalar (t.val.factorial:ℝ)⁻¹) (.read (t,i)))
  have hq := df_formula_bound p (f := fun x i => ∑ t, (t.val.factorial:ℝ)⁻¹ * x (t,i))
    (s := (2*σ+1)*2) (fun x i => by simp [p, Formula.value, Operation.value]) (by
      intro i
      simpa only [Fintype.card_fin] using
        Formula.total_bound (fun t : Fin (2*σ+1) => Formula.binary .mul
          (.scalar (t.val.factorial:ℝ)⁻¹) (.read (t,i))) (s := 1) (fun _ => le_rfl))
  rw [Fintype.card_fin] at hq
  apply (hp.thenDo hq).congr
  intro z i
  rw [Fin.sum_univ_eq_sum_range (fun k => (k.factorial:ℝ)⁻¹ * moment k z i)]
  simp only [numerator, readout, expTaylor, moment, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

end MatrixComplexity.ExactPolynomialAttention
