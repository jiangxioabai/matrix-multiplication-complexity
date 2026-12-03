import MatrixComplexityLean.BilinearAlgorithms
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Division-free arithmetic circuits and bilinear rank

The program is an ordered list of gates with references to previous gates.
Each multiplication gate introduces at most two products of linear forms in
the bidegree-(1,1) component, even if its results are shared.
-/

open MatrixComplexity.BilinearAlgorithms
open scoped BigOperators

noncomputable section

namespace MatrixComplexity.ArithmeticCircuits

inductive Gate (K ι κ : Type*) (n : ℕ)
  | constant (a : K)
  | left (i : ι)
  | right (j : κ)
  | add (u v : Fin n)
  | sub (u v : Fin n)
  | mul (u v : Fin n)

/-- A straight-line program of scalar gates. Newest results have index zero. -/
inductive Program (K ι κ : Type*) : ℕ → Type _
  | empty : Program K ι κ 0
  | push {n : ℕ} (prev : Program K ι κ n) (gate : Gate K ι κ n) :
      Program K ι κ (n + 1)

variable {K ι κ V W : Type*}

def Gate.runWith {n : ℕ} (c : K → V) (l : ι → V) (r : κ → V)
    (add sub mul : V → V → V) (prev : Fin n → V) : Gate K ι κ n → V
  | .constant a => c a
  | .left i => l i
  | .right j => r j
  | .add u v => add (prev u) (prev v)
  | .sub u v => sub (prev u) (prev v)
  | .mul u v => mul (prev u) (prev v)

def Program.runWith (c : K → V) (l : ι → V) (r : κ → V)
    (add sub mul : V → V → V) {n : ℕ} : Program K ι κ n → Fin n → V
  | .empty => Fin.elim0
  | .push prev gate =>
    let results := prev.runWith c l r add sub mul
    Fin.cons (gate.runWith c l r add sub mul results) results

/-- The number of multiplication gates, counting each shared gate once. -/
def Program.multiplications {n : ℕ} : Program K ι κ n → ℕ
  | .empty => 0
  | .push prev (.mul ..) => prev.multiplications + 1
  | .push prev _ => prev.multiplications

theorem Program.multiplications_le_length {n : ℕ} (P : Program K ι κ n) :
    P.multiplications ≤ n := by
  induction P with
  | empty => rfl
  | push prev gate ih =>
    cases gate <;> simp only [Program.multiplications] <;> omega

variable [CommRing K]

def Program.eval [Ring V] {n : ℕ} (P : Program K ι κ n)
    (c : K →+* V) (l : ι → V) (r : κ → V) : Fin n → V :=
  P.runWith c l r (· + ·) (· - ·) (· * ·)

private theorem Program.eval_map [Ring V] [Ring W] {n : ℕ}
    (P : Program K ι κ n) (c : K →+* V) (l : ι → V) (r : κ → V)
    (f : V →+* W) (g : Fin n) :
    f (P.eval c l r g) = P.eval (f.comp c) (f ∘ l) (f ∘ r) g := by
  induction P with
  | empty => exact Fin.elim0 g
  | push prev gate ih =>
    refine Fin.cases ?_ (fun h => ?_) g
    · simp only [Program.eval, Program.runWith, Fin.cons_zero]
      change f (gate.runWith _ _ _ _ _ _ (prev.eval c l r)) =
        gate.runWith _ _ _ _ _ _ (prev.eval (f.comp c) (f ∘ l) (f ∘ r))
      cases gate <;> simp [Gate.runWith, ih]
    · exact ih h

section Matrix

variable {m k p : ℕ}

abbrev MatrixProgram (K : Type*) (m k p n : ℕ) :=
  Program K (Fin m × Fin k) (Fin k × Fin p) n

/-- The first four coefficients in the two scalar input blocks, with all higher
coefficients discarded. The two degree-one components are linear forms. -/
structure Jet (K : Type*) [CommRing K] (m k p : ℕ) where
  constant : K
  left : Mat m k K →ₗ[K] K
  right : Mat k p K →ₗ[K] K
  mixed : Mat m k K → Mat k p K → K

namespace Jet

def ofConstant (a : K) : Jet K m k p := ⟨a, 0, 0, fun _ _ => 0⟩
def ofLeft (i : Fin m × Fin k) : Jet K m k p :=
  ⟨0, entryForm i.1 i.2, 0, fun _ _ => 0⟩
def ofRight (j : Fin k × Fin p) : Jet K m k p :=
  ⟨0, 0, entryForm j.1 j.2, fun _ _ => 0⟩

def add (a b : Jet K m k p) : Jet K m k p :=
  ⟨a.constant + b.constant, a.left + b.left, a.right + b.right, a.mixed + b.mixed⟩

def sub (a b : Jet K m k p) : Jet K m k p :=
  ⟨a.constant - b.constant, a.left - b.left, a.right - b.right, a.mixed - b.mixed⟩

def rankOne (l : Mat m k K →ₗ[K] K) (r : Mat k p K →ₗ[K] K) :
    Mat m k K → Mat k p K → K :=
  fun A B => l A * r B

def mul (a b : Jet K m k p) : Jet K m k p :=
  ⟨a.constant * b.constant,
    a.constant • b.left + b.constant • a.left,
    a.constant • b.right + b.constant • a.right,
    (a.constant • b.mixed + rankOne b.left a.right) +
      (rankOne a.left b.right + b.constant • a.mixed)⟩

def eval {n : ℕ} (P : MatrixProgram K m k p n) : Fin n → Jet K m k p :=
  P.runWith ofConstant ofLeft ofRight add sub mul

def coefficientMap : K →+* Polynomial (Polynomial K) :=
  Polynomial.C.comp Polynomial.C

/-- Run the circuit symbolically on A scaled by the outer polynomial variable
and B scaled by the inner polynomial variable. -/
def evalBivariate {n : ℕ} (P : MatrixProgram K m k p n)
    (A : Mat m k K) (B : Mat k p K) : Fin n → Polynomial (Polynomial K) :=
  P.eval coefficientMap
    (fun i => Polynomial.C (Polynomial.C (A i.1 i.2)) * Polynomial.X)
    (fun j => Polynomial.C (Polynomial.C (B j.1 j.2) * Polynomial.X))

private def observed (a : Jet K m k p) (A : Mat m k K) (B : Mat k p K) :
    K × K × K × K :=
  (a.constant, a.left A, a.right B, a.mixed A B)

private def coefficients (f : Polynomial (Polynomial K)) : K × K × K × K :=
  ((f.coeff 0).coeff 0, (f.coeff 1).coeff 0, (f.coeff 0).coeff 1, (f.coeff 1).coeff 1)

private theorem observed_eq_coefficients {n : ℕ} (P : MatrixProgram K m k p n)
    (A : Mat m k K) (B : Mat k p K) (g : Fin n) :
    (eval P g).observed A B = coefficients (evalBivariate P A B g) := by
  induction P with
  | empty => exact Fin.elim0 g
  | push prev gate ih =>
    refine Fin.cases ?_ (fun h => ?_) g
    · simp only [eval, evalBivariate, Program.eval, Program.runWith, Fin.cons_zero]
      change (gate.runWith _ _ _ _ _ _ (eval prev)).observed A B =
        coefficients (gate.runWith _ _ _ _ _ _ (evalBivariate prev A B))
      have eqAt (h) := ih h
      cases gate <;> simp only [Gate.runWith]
      · simp [observed, coefficients, ofConstant, coefficientMap]
      · simp [observed, coefficients, ofLeft]
      · simp [observed, coefficients, ofRight]
      all_goals
        rename_i u v
        have hu := eqAt u
        have hv := eqAt v
        simp only [observed, coefficients, Prod.mk.injEq] at hu hv
        rcases hu with ⟨hu0, huL, huR, huM⟩
        rcases hv with ⟨hv0, hvL, hvR, hvM⟩
        simp [add, sub, mul, observed, coefficients, Polynomial.mul_coeff_one,
          rankOne, smul_eq_mul, hu0, huL, huR, huM, hv0, hvL, hvR, hvM, mul_comm]
    · exact ih h

theorem mixed_eq_bivariateCoeff {n : ℕ} (P : MatrixProgram K m k p n)
    (A : Mat m k K) (B : Mat k p K) (g : Fin n) :
    (eval P g).mixed A B = ((evalBivariate P A B g).coeff 1).coeff 1 :=
  congrArg (fun t => t.2.2.2) (observed_eq_coefficients P A B g)

end Jet

abbrev FormPair (K : Type*) [CommRing K] (m k p : ℕ) :=
  (Mat m k K →ₗ[K] K) × (Mat k p K →ₗ[K] K)

private def bankSpan (S : Finset (FormPair K m k p)) :
    Submodule K (Mat m k K → Mat k p K → K) :=
  Submodule.span K ((fun z : FormPair K m k p => Jet.rankOne z.1 z.2) '' (S : Set _))

private theorem bankSpan_mono {S T : Finset (FormPair K m k p)} (h : S ⊆ T) :
    bankSpan S ≤ bankSpan T :=
  Submodule.span_mono (Set.image_mono h)

private theorem rankOne_mem_bankSpan {S : Finset (FormPair K m k p)}
    {z : FormPair K m k p} (hz : z ∈ S) :
    Jet.rankOne z.1 z.2 ∈ bankSpan S :=
  Submodule.subset_span (Set.mem_image_of_mem _ hz)

open scoped Classical in
private theorem bank_mul {S : Finset (FormPair K m k p)} {a b : Jet K m k p}
    (ha : a.mixed ∈ bankSpan S) (hb : b.mixed ∈ bankSpan S) :
    (Jet.mul a b).mixed ∈ bankSpan (insert (b.left, a.right) (insert (a.left, b.right) S)) := by
  classical
  let T := insert (b.left, a.right) (insert (a.left, b.right) S)
  have hST : S ⊆ T := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have h1 : Jet.rankOne b.left a.right ∈ bankSpan T :=
    rankOne_mem_bankSpan (z := (b.left, a.right)) (by simp [T])
  have h2 : Jet.rankOne a.left b.right ∈ bankSpan T :=
    rankOne_mem_bankSpan (z := (a.left, b.right)) (by simp [T])
  exact (bankSpan T).add_mem ((bankSpan T).add_mem
    ((bankSpan T).smul_mem _ (bankSpan_mono hST hb)) h1)
    ((bankSpan T).add_mem h2 ((bankSpan T).smul_mem _ (bankSpan_mono hST ha)))

/-- All mixed components belong to one common space spanned by at most two
products of linear forms per multiplication gate. -/
private theorem exists_common_bank {n : ℕ} (P : MatrixProgram K m k p n) :
    ∃ S : Finset (FormPair K m k p), S.card ≤ 2 * P.multiplications ∧
      ∀ g, (Jet.eval P g).mixed ∈ bankSpan S := by
  classical
  induction P with
  | empty =>
    refine ⟨∅, by simp [Program.multiplications], fun g => Fin.elim0 g⟩
  | push prev gate ih =>
    obtain ⟨S, hcard, hprev⟩ := ih
    have keep {gate : Gate K (Fin m × Fin k) (Fin k × Fin p) _}
        {T : Finset (FormPair K m k p)}
        (hST : S ⊆ T) (hcount : T.card ≤ 2 * (Program.push prev gate).multiplications)
        (hnew : (Jet.eval (Program.push prev gate) 0).mixed ∈ bankSpan T) :
        ∃ U : Finset (FormPair K m k p),
          U.card ≤ 2 * (Program.push prev gate).multiplications ∧
            ∀ g, (Jet.eval (Program.push prev gate) g).mixed ∈ bankSpan U :=
      ⟨T, hcount, fun g => Fin.cases hnew (fun h => bankSpan_mono hST (hprev h)) g⟩
    cases gate with
    | constant a =>
      exact keep (T := S) (fun _ h => h) hcard ((bankSpan S).zero_mem)
    | left i =>
      exact keep (T := S) (fun _ h => h) hcard ((bankSpan S).zero_mem)
    | right j =>
      exact keep (T := S) (fun _ h => h) hcard ((bankSpan S).zero_mem)
    | add u v =>
      exact keep (T := S) (fun _ h => h) hcard ((bankSpan S).add_mem (hprev u) (hprev v))
    | sub u v =>
      exact keep (T := S) (fun _ h => h) hcard ((bankSpan S).sub_mem (hprev u) (hprev v))
    | mul u v =>
      let a := Jet.eval prev u
      let b := Jet.eval prev v
      let T := insert (b.left, a.right) (insert (a.left, b.right) S)
      refine keep (T := T) ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)) ?_
        (bank_mul (hprev u) (hprev v))
      dsimp [T, Program.multiplications]
      have h1 := Finset.card_insert_le (b.left, a.right) (insert (a.left, b.right) S)
      have h2 := Finset.card_insert_le (a.left, b.right) S
      omega

/-- Correctness of the circuit's mixed coefficient is enough for a rank
bound; higher and lower bidegrees do not contribute to the decomposition. -/
theorem matrixProductPairing_rankAtMost_of_mixed_correct {n : ℕ}
    (P : MatrixProgram K m k p n) (out : Fin m → Fin p → Fin n)
    (correct : ∀ A B i j, (Jet.eval P (out i j)).mixed A B = (A * B) i j) :
    RankAtMost (matrixProductPairing (K := K) (m := m) (n := k) (p := p))
      (2 * P.multiplications) := by
  classical
  obtain ⟨S, hcard, hspan⟩ := exists_common_bank P
  let I := {z : FormPair K m k p // z ∈ S}
  let e := (Fintype.equivFin I).symm
  let z (t : Fin (Fintype.card I)) : FormPair K m k p := (e t).1
  have hz : Set.range (fun t => Jet.rankOne (z t).1 (z t).2) =
      (fun w : FormPair K m k p => Jet.rankOne w.1 w.2) '' (S : Set _) := by
    ext f
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨z t, (e t).2, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨t, ht⟩ := e.surjective (⟨w, hw⟩ : I)
      exact ⟨t, by simp [z, ht]⟩
  have hex : ∀ i j, ∃ c : Fin (Fintype.card I) → K,
      ∑ t, c t • Jet.rankOne (z t).1 (z t).2 = (Jet.eval P (out i j)).mixed := by
    intro i j
    apply (Submodule.mem_span_range_iff_exists_fun K).mp
    rw [hz]
    exact hspan (out i j)
  choose c hc using hex
  let L (t : Fin (Fintype.card I)) : Mat m p K →ₗ[K] K :=
    ∑ i : Fin m, ∑ j : Fin p, c i j t • entryForm i j
  have hentry (A : Mat m k K) (B : Mat k p K) (i : Fin m) (j : Fin p) :
      (A * B) i j = ∑ t, c i j t * ((z t).1 A * (z t).2 B) := by
    rw [← correct A B i j]
    simpa [Finset.sum_apply, Jet.rankOne, smul_eq_mul] using
      (congrFun (congrFun (hc i j) A) B).symm
  refine ⟨Fin (Fintype.card I), ⟨Finset.univ, fun t => (z t).1,
    fun t => (z t).2, L, ?_⟩, ?_⟩
  · intro A B C
    rw [matrixProductPairing_eq_matrix_mul_pairing]
    simp_rw [hentry, Finset.sum_mul]
    calc
      ∑ i, ∑ j, ∑ t, c i j t * ((z t).1 A * (z t).2 B) * C i j =
          ∑ i, ∑ t, ∑ j, c i j t * ((z t).1 A * (z t).2 B) * C i j := by
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ t, ∑ i, ∑ j, c i j t * ((z t).1 A * (z t).2 B) * C i j :=
        Finset.sum_comm
      _ = ∑ t, (z t).1 A * (z t).2 B * L t C := by
        apply Finset.sum_congr rfl
        intro t _
        simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, entryForm_apply,
          smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ac_rfl
  · simpa [I] using hcard

/-- Symbolic matrix multiplication in independently scaled inputs implies
the corresponding finite bilinear rank bound over any commutative ring. -/
theorem matrixProductPairing_rankAtMost_of_polynomial_correct {n : ℕ}
    (P : MatrixProgram K m k p n) (out : Fin m → Fin p → Fin n)
    (correct : ∀ A B i j,
      Jet.evalBivariate P A B (out i j) =
        Polynomial.C (Polynomial.C ((A * B) i j) * Polynomial.X) * Polynomial.X) :
    RankAtMost (matrixProductPairing (K := K) (m := m) (n := k) (p := p))
      (2 * P.multiplications) := by
  apply matrixProductPairing_rankAtMost_of_mixed_correct P out
  intro A B i j
  rw [Jet.mixed_eq_bivariateCoeff, correct]
  simp

private def evalBoth (s t : K) : Polynomial (Polynomial K) →+* K :=
  (Polynomial.evalRingHom t).comp (Polynomial.evalRingHom (Polynomial.C s))

private theorem evalBivariate_evalBoth {n : ℕ}
    (P : MatrixProgram K m k p n) (A : Mat m k K) (B : Mat k p K)
    (s t : K) (g : Fin n) :
    evalBoth s t (Jet.evalBivariate P A B g) =
      P.eval (RingHom.id K) (fun i => (s • A) i.1 i.2)
        (fun j => (t • B) j.1 j.2) g := by
  unfold Jet.evalBivariate
  rw [Program.eval_map]
  congr 1
  · ext a
    simp only [evalBoth, Jet.coefficientMap, RingHom.comp_apply, RingHom.id_apply,
      Polynomial.coe_evalRingHom, Polynomial.eval_C]
  · funext i
    simp only [Function.comp_apply, evalBoth, RingHom.comp_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Matrix.smul_apply, smul_eq_mul]
    ac_rfl
  · funext j
    simp only [Function.comp_apply, evalBoth, RingHom.comp_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Matrix.smul_apply, smul_eq_mul]
    ac_rfl

private theorem polynomial_eq_of_evalBoth_eq [IsDomain K] [Infinite K]
    (f h : Polynomial (Polynomial K)) (heq : ∀ s t, evalBoth s t f = evalBoth s t h) :
    f = h := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Polynomial.C_injective (R := K))).mono ?_
  rintro _ ⟨s, rfl⟩
  change f.eval (Polynomial.C s) = h.eval (Polynomial.C s)
  apply Polynomial.funext
  intro t
  exact heq s t

/-- A division-free circuit that multiplies matrices over an infinite domain
gives a rank bound of twice its multiplication-gate count. The proof passes
from functional correctness to polynomial correctness in two scaling variables. -/
theorem matrixProductPairing_rankAtMost_of_correct [IsDomain K] [Infinite K] {n : ℕ}
    (P : MatrixProgram K m k p n) (out : Fin m → Fin p → Fin n)
    (correct : ∀ (A : Mat m k K) (B : Mat k p K) i j,
      P.eval (RingHom.id K) (fun u => A u.1 u.2) (fun v => B v.1 v.2) (out i j) =
        (A * B) i j) :
    RankAtMost (matrixProductPairing (K := K) (m := m) (n := k) (p := p))
      (2 * P.multiplications) := by
  apply matrixProductPairing_rankAtMost_of_polynomial_correct P out
  intro A B i j
  apply polynomial_eq_of_evalBoth_eq
  intro s t
  rw [evalBivariate_evalBoth, correct]
  simp only [evalBoth, RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
    smul_eq_mul]
  ac_rfl

end Matrix
end MatrixComplexity.ArithmeticCircuits
