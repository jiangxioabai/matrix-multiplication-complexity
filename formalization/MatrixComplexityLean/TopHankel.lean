import MatrixComplexityLean.TopGap
import MatrixComplexityLean.TopBinary
import MatrixComplexityLean.CircuitFiniteOperations

/-! # Fixed-length power sums and strongly regular Hankel elimination -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


open ArithmeticFormula

def FastPowerSums (C : ℕ) :=
  ∀ (I : Type) [Fintype I] (k : ℕ), k ≤ Fintype.card I →
    DF (fun (z : Data I) (j : Fin (2*k)) => ∑ i, z i ^ j.val) (fast C (Fintype.card I))

def hankel {k : ℕ} (p : Data (Fin (2*k))) (l : ℕ) (hl : l ≤ k) :
    Matrix (Fin l) (Fin l) ℝ := Matrix.of (fun i j => p ⟨i.val+j.val,by omega⟩)

/-- Division-free numerator and denominator of the pivot-free structured
determinant algorithm. The polynomial identity also holds off its regular set. -/
def FastHankel (C : ℕ) :=
  ∀ k : ℕ, 0 < k → ∃ r : Data (Fin (2*k)) → Data Bool, DF r (fast C k) ∧
    ∀ p, r p true = (hankel p k le_rfl).det * r p false ∧
      ((∀ l, ∀ h : l ≤ k, 0 < l → (hankel p l h).det ≠ 0) → r p false ≠ 0)

variable {C k : ℕ}

theorem moment_circuit (hp : FastPowerSums C) (hd : FastHankel C)
    (hk : 0 < k) (hm : k ≤ Fintype.card I) :
    ∃ r : Data I → Data Bool, DF r (2*fast C (Fintype.card I)) ∧
      ∀ z, r z true = (moments z k).det * r z false ∧
      (k ≤ distinct z → r z false ≠ 0) ∧ (r z true ≠ 0 ↔ k ≤ distinct z) := by
  obtain ⟨v,hv,ev⟩ := hd k hk
  let p (z : Data I) (j : Fin (2*k)) := ∑ i, z i ^ j.val
  refine ⟨fun z => v (p z),((hp I k hm).thenDo hv).mono
    (by have := fast_le C hm; omega),?_⟩
  intro z
  have he : v (p z) true = (moments z k).det * v (p z) false := (ev (p z)).1
  have hz (h : k ≤ distinct z) : v (p z) false ≠ 0 :=
    (ev (p z)).2 (fun l hl _ => (moments_test z l).mpr (hl.trans h))
  refine ⟨he,hz,?_⟩
  dsimp only
  rw [he,mul_ne_zero_iff,moments_test]
  exact ⟨And.left,fun h => ⟨h,hz h⟩⟩

abbrev ScalarCost (f : Data I → ℝ) (s : ℕ) := DF (fun x (_ : Unit) => f x) s

variable {f g : Data I → ℝ} {s t : ℕ}

theorem scalar_mul (hf : ScalarCost f s) (hg : ScalarCost g t) :
    ScalarCost (fun x => f x * g x) (s+t+1) := by
  simpa using! (hf.pair hg).thenDo (df_op .mul (Sum.inl : Unit → Unit ⊕ Unit) Sum.inr)

theorem scalar_add (hf : ScalarCost f s) (hg : ScalarCost g t) :
    ScalarCost (fun x => f x + g x) (s+t+1) := by
  simpa using! (hf.pair hg).thenDo (df_op .add (Sum.inl : Unit → Unit ⊕ Unit) Sum.inr)

theorem scalar_const (c : ℝ) : ScalarCost (I := I) (fun _ => c) 0 := by
  simpa [Formula.value,Formula.operations] using df_formula (I := I) (fun _ : Unit => .scalar c)

theorem scalar_pow (hf : ScalarCost f s) (k : ℕ) :
    ScalarCost (fun x => f x ^ k) (s+k) := by
  simpa [Formula.pow_operations,Formula.value,Formula.operations] using
    hf.thenDo (df_formula (fun _ : Unit => (Formula.read ()).pow k))

theorem mag_cost (k : ℕ) : ScalarCost (fun z : Data I => mag z k)
    (4*Fintype.card I+3*k+6) := by
  have h : ScalarCost (fun z : Data I => ∑ i, z i^2) (Fintype.card I*2) := by
    simpa [sq] using (df_dot (fun (_ : Unit) (i : I) => i) (fun _ i => i))
  have hb : ScalarCost (heightBound (I := I)) (Fintype.card I*2+2) := by
    simpa [heightBound,ScalarCost] using scalar_mul (scalar_const 4) (scalar_add (scalar_const 1) h)
  exact (scalar_mul (scalar_mul (scalar_const (((Fintype.card I : ℝ)+1)^k))
    (scalar_pow hb k)) (scalar_pow (scalar_pow hb k) k)).mono (by omega)

theorem ratio_bound {a b u : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (he : a ≤ u^2 * b) :
    a < |u| * (2*(a+b)) := by
  have hu : 0 < |u| := abs_pos.mpr (by intro h; subst u; simp at he; linarith)
  rcases le_total |u| 1 with h|h
  · rw [← sq_abs] at he
    have hc := mul_le_mul_of_nonneg_right (show |u|^2 ≤ |u| by nlinarith) hb
    nlinarith [mul_pos hu ha]
  · nlinarith [mul_nonneg hu.le hb]

end MatrixComplexity.BatchedTop1
