import MatrixComplexityLean.ArithmeticCircuitDivision
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix

/-!
# Arithmetic circuits correct on an open domain

Near a regular real input, independent translations along two matrix
directions remain in the correctness domain on a product of intervals.
An identity for rational outputs there gives a polynomial identity after
clearing denominators. Applying the infinite-roots lemma in each variable
then gives the symbolic correctness needed by the division rank bridge.
-/

noncomputable section

open MatrixComplexity.BilinearAlgorithms
open scoped BigOperators Topology

namespace MatrixComplexity.ArithmeticCircuitDivision

variable {K : Type*} [Field K] {m k p : ℕ}

/-- Evaluate first the outer scaling variable and then the inner one. -/
def evalBoth (s t : K) : Bivar K →+* K :=
  (Polynomial.evalRingHom t).comp (Polynomial.evalRingHom (Polynomial.C s))

private theorem evalBoth_const (s t a : K) :
    evalBoth s t (Polynomial.C (Polynomial.C a)) = a := by
  simp only [evalBoth, RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C]

private theorem evalBoth_left (s t a₀ a : K) :
    evalBoth s t (Polynomial.C (Polynomial.C a₀) + Polynomial.C (Polynomial.C a) * Polynomial.X) =
      a₀ + s * a := by
  simp only [evalBoth, RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ac_rfl

private theorem evalBoth_right (s t b₀ b : K) :
    evalBoth s t (Polynomial.C (Polynomial.C b₀ + Polynomial.C b * Polynomial.X)) =
      b₀ + t * b := by
  simp only [evalBoth, RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ac_rfl

/-- At a regular translated input, the symbolic fraction represents the
ordinary scalar value of every gate. -/
theorem Program.evalRational_represents_evalAtPoint {n : ℕ} (P : MatrixProgram K m k p n)
    (A₀ A : Mat m k K) (B₀ B : Mat k p K) (s t : K)
    (h : P.RegularAt (A₀ + s • A) (B₀ + t • B)) (g : Fin n) :
    Fraction.Represents (evalBoth s t) (P.evalRational A₀ A B₀ B g)
      (P.evalAtPoint (A₀ + s • A) (B₀ + t • B) g) := by
  induction P with
  | empty => exact Fin.elim0 g
  | push prev gate ih =>
    have hp : prev.RegularAt (A₀ + s • A) (B₀ + t • B) := by
      cases gate with
      | basic _ => exact h
      | div _ _ => exact h.1
    have hprev := ih hp
    refine Fin.cases ?_ hprev g
    simp only [Program.evalRational, Program.evalAtPoint, Program.runWith, Fin.cons_zero]
    change Fraction.Represents (evalBoth s t)
      (gate.runWith _ _ _ _ _ _ _ (prev.evalRational A₀ A B₀ B))
      (gate.runWith _ _ _ _ _ _ _ (prev.evalAtPoint (A₀ + s • A) (B₀ + t • B)))
    cases gate with
    | basic g =>
      cases g with
      | constant a =>
        let x : Bivar K := Polynomial.C (Polynomial.C a)
        change Fraction.Represents (evalBoth s t) (Fraction.of x) a
        simpa only [x, evalBoth_const] using
          (Fraction.represents_of (R := Bivar K) (V := K) (evalBoth s t) x)
      | left i =>
        let x : Bivar K := Polynomial.C (Polynomial.C (A₀ i.1 i.2)) +
          Polynomial.C (Polynomial.C (A i.1 i.2)) * Polynomial.X
        change Fraction.Represents (evalBoth s t) (Fraction.of x) ((A₀ + s • A) i.1 i.2)
        simpa only [x, evalBoth_left, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
          (Fraction.represents_of (R := Bivar K) (V := K) (evalBoth s t) x)
      | right j =>
        let x : Bivar K := Polynomial.C
          (Polynomial.C (B₀ j.1 j.2) + Polynomial.C (B j.1 j.2) * Polynomial.X)
        change Fraction.Represents (evalBoth s t) (Fraction.of x) ((B₀ + t • B) j.1 j.2)
        simpa only [x, evalBoth_right, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
          (Fraction.represents_of (R := Bivar K) (V := K) (evalBoth s t) x)
      | add a b => exact Fraction.represents_add (hprev a) (hprev b)
      | sub a b => exact Fraction.represents_sub (hprev a) (hprev b)
      | mul a b => exact Fraction.represents_mul (hprev a) (hprev b)
    | div a b =>
      exact Fraction.represents_div (hprev a) (hprev b) (isUnit_iff_ne_zero.mpr h.2)
        (div_mul_cancel₀ _ h.2)

theorem evalBoth_matrixProductAlong (A₀ A : Mat m k K) (B₀ B : Mat k p K) (s t : K)
    (i : Fin m) (j : Fin p) :
    evalBoth s t (matrixProductAlong A₀ A B₀ B i j) =
      ((A₀ + s • A) * (B₀ + t • B)) i j := by
  rw [Matrix.mul_apply]
  change evalBoth s t (∑ u : Fin k,
    (Polynomial.C (Polynomial.C (A₀ i u)) + Polynomial.C (Polynomial.C (A i u)) *
      Polynomial.X) * Polynomial.C (Polynomial.C (B₀ u j) + Polynomial.C (B u j) *
        Polynomial.X)) = _
  simp only [map_sum, map_mul, evalBoth_left, evalBoth_right, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]

/-- Values on the Cartesian product of two infinite sets determine a
bivariate polynomial. -/
theorem eq_of_evalBoth_eq_on_infinite_sets {S T : Set K} (hS : S.Infinite) (hT : T.Infinite)
    {f g : Bivar K} (h : ∀ s ∈ S, ∀ t ∈ T, evalBoth s t f = evalBoth s t g) : f = g := by
  have hout : (Polynomial.C '' S).Infinite :=
    hS.image (Polynomial.C_injective (R := K)).injOn
  apply Polynomial.eq_of_infinite_eval_eq
  apply hout.mono
  rintro _ ⟨s, hs, rfl⟩
  change f.eval (Polynomial.C s) = g.eval (Polynomial.C s)
  apply Polynomial.eq_of_infinite_eval_eq
  apply hT.mono
  intro t ht
  exact h s hs t ht

private theorem exists_interval_rectangle
    {U : Set (Mat m k ℝ × Mat k p ℝ)} (hU : IsOpen U)
    {A₀ : Mat m k ℝ} {B₀ : Mat k p ℝ} (hbase : (A₀, B₀) ∈ U)
    (A : Mat m k ℝ) (B : Mat k p ℝ) :
    ∃ S T : Set ℝ, S.Infinite ∧ T.Infinite ∧
      ∀ s ∈ S, ∀ t ∈ T, (A₀ + s • A, B₀ + t • B) ∈ U := by
  let F (x : ℝ × ℝ) := (A₀ + x.1 • A, B₀ + x.2 • B)
  have hF : Continuous F := by
    apply Continuous.prodMk
    · apply continuous_matrix
      intro i j
      change Continuous (fun x : ℝ × ℝ => A₀ i j + x.1 * A i j)
      exact continuous_const.add (continuous_fst.mul continuous_const)
    · apply continuous_matrix
      intro i j
      change Continuous (fun x : ℝ × ℝ => B₀ i j + x.2 * B i j)
      exact continuous_const.add (continuous_snd.mul continuous_const)
  have hpre : F ⁻¹' U ∈ 𝓝 ((0, 0) : ℝ × ℝ) := by
    apply (hU.preimage hF).mem_nhds
    simpa [F, Set.mem_preimage] using hbase
  obtain ⟨S, hS, T, hT, hrect⟩ := mem_nhds_prod_iff.mp hpre
  obtain ⟨a, b, h₀, hSsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hS
  obtain ⟨c, d, h₁, hTsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hT
  refine ⟨Set.Ioo a b, Set.Ioo c d, Set.Ioo_infinite (h₀.1.trans h₀.2),
    Set.Ioo_infinite (h₁.1.trans h₁.2), ?_⟩
  intro s hs t ht
  have hst : (s, t) ∈ S ×ˢ T := ⟨hSsub hs, hTsub ht⟩
  exact hrect hst

/-- Correctness on any nonempty open regular real domain implies the exact
rank bound for an arithmetic circuit with division. -/
theorem matrixProductPairing_rankAtMost_of_open_correct {n : ℕ}
    (P : MatrixProgram ℝ m k p n) (out : Fin m → Fin p → Fin n)
    {U : Set (Mat m k ℝ × Mat k p ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hregular : ∀ A B, (A, B) ∈ U → P.RegularAt A B)
    (hcorrect : ∀ A B, (A, B) ∈ U → ∀ i j, P.evalAtPoint A B (out i j) = (A * B) i j) :
    RankAtMost (matrixProductPairing (K := ℝ) (m := m) (n := k) (p := p))
      (2 * P.products) := by
  obtain ⟨⟨A₀, B₀⟩, hbase⟩ := hne
  apply matrixProductPairing_rankAtMost_of_symbolic_correct P out A₀ B₀
    (hregular _ _ hbase)
  intro A B i j
  let v := P.evalRational A₀ A B₀ B (out i j)
  change v.num = matrixProductAlong A₀ A B₀ B i j * v.den
  obtain ⟨S, T, hs, ht, hrect⟩ := exists_interval_rectangle hU hbase A B
  apply eq_of_evalBoth_eq_on_infinite_sets hs ht
  intro s hs' t ht'
  have hu := hrect s hs' t ht'
  have hrepr := P.evalRational_represents_evalAtPoint A₀ A B₀ B s t
    (hregular _ _ hu) (out i j)
  rw [map_mul, evalBoth_matrixProductAlong, ← hcorrect _ _ hu i j]
  exact hrepr.2.symm

end MatrixComplexity.ArithmeticCircuitDivision
