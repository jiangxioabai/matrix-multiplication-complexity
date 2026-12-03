import MatrixComplexityLean.ArithmeticCircuits
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Division gates at a regular base point

The mixed coefficient of a quotient is obtained from the identity
quotient times denominator equals numerator. Besides the old mixed components,
each division gate contributes two products of linear forms. A nested
square-zero extension gives this calculation a ring semantics.
-/

noncomputable section

open MatrixComplexity.BilinearAlgorithms
open MatrixComplexity.ArithmeticCircuits (Jet FormPair)
open scoped BigOperators

namespace MatrixComplexity.ArithmeticCircuitDivision

variable {K ι κ V : Type*}

/-- A scalar arithmetic instruction with references to earlier instructions. -/
inductive Gate (K ι κ : Type*) (n : ℕ)
  | basic (g : ArithmeticCircuits.Gate K ι κ n)
  | div (a b : Fin n)

/-- A straight-line program that also allows division. -/
inductive Program (K ι κ : Type*) : ℕ → Type _
  | empty : Program K ι κ 0
  | push {n : ℕ} (prev : Program K ι κ n) (gate : Gate K ι κ n) :
      Program K ι κ (n + 1)

def Gate.runWith {n : ℕ} (c : K → V) (l : ι → V) (r : κ → V)
    (add sub mul div : V → V → V) (prev : Fin n → V) : Gate K ι κ n → V
  | .basic g => g.runWith c l r add sub mul prev
  | .div a b => div (prev a) (prev b)

def Program.runWith (c : K → V) (l : ι → V) (r : κ → V)
    (add sub mul div : V → V → V) {n : ℕ} : Program K ι κ n → Fin n → V
  | .empty => Fin.elim0
  | .push prev gate =>
    let results := prev.runWith c l r add sub mul div
    Fin.cons (gate.runWith c l r add sub mul div results) results

/-- Multiplication and division instructions, with shared results counted once. -/
def Program.products {n : ℕ} : Program K ι κ n → ℕ
  | .empty => 0
  | .push prev (.basic (.mul ..)) => prev.products + 1
  | .push prev (.div ..) => prev.products + 1
  | .push prev _ => prev.products

variable [Field K] {m k p : ℕ}

abbrev MatrixProgram (K : Type*) (m k p n : ℕ) :=
  Program K (Fin m × Fin k) (Fin k × Fin p) n

def leftAt (A₀ : Mat m k K) (i : Fin m × Fin k) : Jet K m k p :=
  { Jet.ofLeft i with constant := A₀ i.1 i.2 }

def rightAt (B₀ : Mat k p K) (j : Fin k × Fin p) : Jet K m k p :=
  { Jet.ofRight j with constant := B₀ j.1 j.2 }

def quotientLeft (a b : Jet K m k p) : Mat m k K →ₗ[K] K :=
  b.constant⁻¹ • (a.left - (a.constant / b.constant) • b.left)

def quotientRight (a b : Jet K m k p) : Mat k p K →ₗ[K] K :=
  b.constant⁻¹ • (a.right - (a.constant / b.constant) • b.right)

/-- The first coefficients of a quotient, computed from the product
identity relating the quotient, denominator and numerator. -/
def quotient (a b : Jet K m k p) : Jet K m k p :=
  ⟨a.constant / b.constant, quotientLeft a b, quotientRight a b,
    b.constant⁻¹ • (a.mixed - (a.constant / b.constant) • b.mixed -
      Jet.rankOne b.left (quotientRight a b) - Jet.rankOne (quotientLeft a b) b.right)⟩

/-- The inputs of a program are translated by the base matrices. -/
def Program.evalJet {n : ℕ} (P : MatrixProgram K m k p n)
    (A₀ : Mat m k K) (B₀ : Mat k p K) : Fin n → Jet K m k p :=
  P.runWith Jet.ofConstant (leftAt A₀) (rightAt B₀) Jet.add Jet.sub Jet.mul quotient

/-- Ordinary scalar evaluation at the chosen matrices. -/
def Program.evalAtPoint {n : ℕ} (P : MatrixProgram K m k p n)
    (A₀ : Mat m k K) (B₀ : Mat k p K) : Fin n → K :=
  P.runWith id (fun i => A₀ i.1 i.2) (fun j => B₀ j.1 j.2)
    (· + ·) (· - ·) (· * ·) (· / ·)

theorem Program.evalJet_constant_eq_evalAtPoint {n : ℕ} (P : MatrixProgram K m k p n)
    (A₀ : Mat m k K) (B₀ : Mat k p K) (g : Fin n) :
    (P.evalJet A₀ B₀ g).constant = P.evalAtPoint A₀ B₀ g := by
  induction P with
  | empty => exact Fin.elim0 g
  | push prev gate ih =>
    refine Fin.cases ?_ ih g
    simp only [Program.evalJet, Program.evalAtPoint, Program.runWith, Fin.cons_zero]
    change (gate.runWith _ _ _ _ _ _ _ (prev.evalJet A₀ B₀)).constant =
      gate.runWith _ _ _ _ _ _ _ (prev.evalAtPoint A₀ B₀)
    cases gate with
    | basic g =>
      cases g <;> simp [Gate.runWith, ArithmeticCircuits.Gate.runWith, Jet.ofConstant,
        leftAt, rightAt, Jet.add, Jet.sub, Jet.mul, ih]
    | div a b => simp [Gate.runWith, quotient, ih]

/-- Each denominator is nonzero at the base input. -/
def Program.RegularAt (A₀ : Mat m k K) (B₀ : Mat k p K) {n : ℕ} :
    MatrixProgram K m k p n → Prop
  | .empty => True
  | .push prev (.div _ b) => prev.RegularAt A₀ B₀ ∧ prev.evalAtPoint A₀ B₀ b ≠ 0
  | .push prev (.basic _) => prev.RegularAt A₀ B₀

/-- The scalar algebra in which the two input directions square to zero. -/
abbrev DualPair (K : Type*) :=
  TrivSqZeroExt (TrivSqZeroExt K K) (TrivSqZeroExt K K)

omit [Field K] in
private def pack (c r l b : K) : DualPair K := ((c, r), (l, b))

omit [Field K] in
@[simp] private theorem pack_ff (c r l b : K) : (pack c r l b).fst.fst = c := rfl
omit [Field K] in
@[simp] private theorem pack_fs (c r l b : K) : (pack c r l b).fst.snd = r := rfl
omit [Field K] in
@[simp] private theorem pack_sf (c r l b : K) : (pack c r l b).snd.fst = l := rfl
omit [Field K] in
@[simp] private theorem pack_ss (c r l b : K) : (pack c r l b).snd.snd = b := rfl

private theorem pack_mul (c r l b c' r' l' b' : K) :
    pack c r l b * pack c' r' l' b' =
      pack (c * c') (c * r' + r * c') (c * l' + l * c')
        ((c * b' + r * l') + (l * r' + b * c')) := rfl

private theorem pack_add (c r l b c' r' l' b' : K) :
    pack c r l b + pack c' r' l' b' = pack (c + c') (r + r') (l + l') (b + b') := rfl

/-- Evaluate the four coefficients on the chosen input directions. -/
def observe (a : Jet K m k p) (A : Mat m k K) (B : Mat k p K) : DualPair K :=
  pack a.constant (a.right B) (a.left A) (a.mixed A B)

@[simp] theorem observe_add (a b : Jet K m k p) (A : Mat m k K) (B : Mat k p K) :
    observe (a.add b) A B = observe a A B + observe b A B := rfl

@[simp] theorem observe_sub (a b : Jet K m k p) (A : Mat m k K) (B : Mat k p K) :
    observe (a.sub b) A B = observe a A B - observe b A B := rfl

theorem observe_mul (a b : Jet K m k p) (A : Mat m k K) (B : Mat k p K) :
    observe (a.mul b) A B = observe a A B * observe b A B := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
  all_goals
    simp only [observe, pack_mul, pack_ff, pack_fs, pack_sf, pack_ss, Jet.mul, Jet.rankOne, smul_eq_mul,
      LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply] <;> ring

theorem isUnit_observe {b : Jet K m k p} (hb : b.constant ≠ 0)
    (A : Mat m k K) (B : Mat k p K) : IsUnit (observe b A B) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.isUnit_iff_isUnit_fst]
  exact isUnit_iff_ne_zero.mpr hb

/-- The quotient coefficients give an exact solution in the square-zero algebra. -/
theorem observe_quotient_mul (a b : Jet K m k p) (hb : b.constant ≠ 0)
    (A : Mat m k K) (B : Mat k p K) :
    observe (quotient a b) A B * observe b A B = observe a A B := by
  rw [← observe_mul]
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
  all_goals
    simp only [observe, pack_ff, pack_fs, pack_sf, pack_ss, Jet.mul, quotient,
      quotientLeft, quotientRight, Jet.rankOne, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hb] <;> ring

/-- A symbolic rational expression keeps its numerator and denominator as
polynomials, without cancelling common factors. -/
structure Fraction (R : Type*) where
  num : R
  den : R

namespace Fraction

variable {R : Type*} [CommRing R]

def of (x : R) : Fraction R := ⟨x, 1⟩

def add (x y : Fraction R) : Fraction R :=
  ⟨x.num * y.den + x.den * y.num, x.den * y.den⟩

def sub (x y : Fraction R) : Fraction R :=
  ⟨x.num * y.den - x.den * y.num, x.den * y.den⟩

def mul (x y : Fraction R) : Fraction R := ⟨x.num * y.num, x.den * y.den⟩

def div (x y : Fraction R) : Fraction R := ⟨x.num * y.den, x.den * y.num⟩

variable [CommRing V]

/-- A regular fraction represents a value if denominator clearance holds and
its denominator is invertible in the target algebra. -/
def Represents (f : R →+* V) (e : Fraction R) (x : V) : Prop :=
  IsUnit (f e.den) ∧ x * f e.den = f e.num

theorem represents_of (f : R →+* V) (x : R) : Represents f (of x) (f x) := by
  simp [Represents, of]

theorem represents_add {f : R →+* V} {e₁ e₂ : Fraction R} {x y : V}
    (hx : Represents f e₁ x) (hy : Represents f e₂ y) :
    Represents f (add e₁ e₂) (x + y) := by
  refine ⟨by simpa [add] using hx.1.mul hy.1, ?_⟩
  simp only [add, map_mul, map_add]
  rw [← hx.2, ← hy.2]
  ring

theorem represents_sub {f : R →+* V} {e₁ e₂ : Fraction R} {x y : V}
    (hx : Represents f e₁ x) (hy : Represents f e₂ y) :
    Represents f (sub e₁ e₂) (x - y) := by
  refine ⟨by simpa [sub] using hx.1.mul hy.1, ?_⟩
  simp only [sub, map_mul, map_sub]
  rw [← hx.2, ← hy.2]
  ring

theorem represents_mul {f : R →+* V} {e₁ e₂ : Fraction R} {x y : V}
    (hx : Represents f e₁ x) (hy : Represents f e₂ y) :
    Represents f (mul e₁ e₂) (x * y) := by
  refine ⟨by simpa [mul] using hx.1.mul hy.1, ?_⟩
  simp only [mul, map_mul]
  rw [← hx.2, ← hy.2]
  ring

theorem represents_div {f : R →+* V} {e₁ e₂ : Fraction R} {x y z : V}
    (hx : Represents f e₁ x) (hy : Represents f e₂ y) (hunit : IsUnit y)
    (hdiv : z * y = x) : Represents f (div e₁ e₂) z := by
  have hnum : IsUnit (f e₂.num) := hy.2 ▸ hunit.mul hy.1
  refine ⟨by simpa [div] using hx.1.mul hnum, ?_⟩
  simp only [div, map_mul]
  rw [← hx.2, ← hy.2, ← hdiv]
  ring

theorem Represents.eq_of_num_eq {f : R →+* V} {e : Fraction R} {x : V}
    (h : Represents f e x) {q : R} (heq : e.num = q * e.den) : x = f q := by
  apply h.1.mul_right_cancel
  rw [h.2, heq, map_mul]

end Fraction

abbrev Bivar (K : Type*) [Semiring K] := Polynomial (Polynomial K)

private def alongLeft (a₀ a : K) : Bivar K :=
  Polynomial.C (Polynomial.C a₀) + Polynomial.C (Polynomial.C a) * Polynomial.X

private def alongRight (b₀ b : K) : Bivar K :=
  Polynomial.C (Polynomial.C b₀ + Polynomial.C b * Polynomial.X)

private def innerJet : Polynomial K →+* TrivSqZeroExt K K :=
  Polynomial.eval₂RingHom (TrivSqZeroExt.inlHom K K) ((0, 1) : TrivSqZeroExt K K)

private theorem innerJet_C (a : K) :
    innerJet (Polynomial.C a) = (TrivSqZeroExt.inl a : TrivSqZeroExt K K) :=
  Polynomial.eval₂_C (TrivSqZeroExt.inlHom K K) ((0, 1) : TrivSqZeroExt K K)

private theorem innerJet_X :
    innerJet (Polynomial.X : Polynomial K) = ((0, 1) : TrivSqZeroExt K K) :=
  Polynomial.eval₂_X (TrivSqZeroExt.inlHom K K) ((0, 1) : TrivSqZeroExt K K)

/-- Evaluation at two independent square-zero variables. -/
def bivarJet : Bivar K →+* DualPair K :=
  Polynomial.eval₂RingHom
    ((TrivSqZeroExt.inlHom (TrivSqZeroExt K K) (TrivSqZeroExt K K)).comp innerJet)
    (pack (K := K) 0 0 1 0)

private theorem bivarJet_const (a : K) :
    bivarJet (Polynomial.C (Polynomial.C a)) = pack a 0 0 0 := by
  change _ = TrivSqZeroExt.inl (TrivSqZeroExt.inl a)
  simp only [bivarJet, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    RingHom.comp_apply, TrivSqZeroExt.inlHom_apply]
  rw [innerJet_C]

private theorem bivarJet_left (a₀ a : K) :
    bivarJet (alongLeft a₀ a) = pack a₀ 0 a 0 := by
  rw [alongLeft, map_add, map_mul, bivarJet_const, bivarJet_const]
  rw [show bivarJet (Polynomial.X : Bivar K) = pack 0 0 1 0 by
    simp only [bivarJet, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]]
  simp [pack_mul, pack_add]

private theorem bivarJet_right (b₀ b : K) :
    bivarJet (alongRight b₀ b) = pack b₀ b 0 0 := by
  change _ = TrivSqZeroExt.inl ((b₀, b) : TrivSqZeroExt K K)
  simp only [alongRight, bivarJet, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    RingHom.comp_apply, TrivSqZeroExt.inlHom_apply]
  congr 1
  rw [map_add, map_mul, innerJet_C, innerJet_C, innerJet_X]
  change ((b₀ + b * 0, 0 + (b * 1 + 0 * 0)) : TrivSqZeroExt K K) = (b₀, b)
  simp

/-- Symbolic execution with base inputs plus two independent scaling variables. -/
def Program.evalRational {n : ℕ} (P : MatrixProgram K m k p n)
    (A₀ A : Mat m k K) (B₀ B : Mat k p K) : Fin n → Fraction (Bivar K) :=
  P.runWith (V := Fraction (Bivar K)) (fun a => Fraction.of (Polynomial.C (Polynomial.C a)))
    (fun i => Fraction.of (alongLeft (A₀ i.1 i.2) (A i.1 i.2)))
    (fun j => Fraction.of (alongRight (B₀ j.1 j.2) (B j.1 j.2)))
    Fraction.add Fraction.sub Fraction.mul Fraction.div

/-- At a regular base point, the symbolic rational program and the jet
program agree in the square-zero algebra. -/
theorem Program.evalRational_represents_evalJet {n : ℕ} (P : MatrixProgram K m k p n)
    (A₀ A : Mat m k K) (B₀ B : Mat k p K) (h : P.RegularAt A₀ B₀) (g : Fin n) :
    Fraction.Represents bivarJet (P.evalRational A₀ A B₀ B g)
      (observe (P.evalJet A₀ B₀ g) A B) := by
  induction P with
  | empty => exact Fin.elim0 g
  | push prev gate ih =>
    have hp : prev.RegularAt A₀ B₀ := by
      cases gate with
      | basic _ => exact h
      | div _ _ => exact h.1
    have hprev := ih hp
    refine Fin.cases ?_ hprev g
    simp only [Program.evalRational, Program.evalJet, Program.runWith, Fin.cons_zero]
    change Fraction.Represents bivarJet
      (gate.runWith _ _ _ _ _ _ _ (prev.evalRational A₀ A B₀ B))
      (observe (gate.runWith _ _ _ _ _ _ _ (prev.evalJet A₀ B₀)) A B)
    cases gate with
    | basic g =>
      cases g with
      | constant a =>
        change Fraction.Represents bivarJet (Fraction.of (Polynomial.C (Polynomial.C a)))
          (pack a 0 0 0)
        rw [← bivarJet_const]
        exact Fraction.represents_of (R := Bivar K) (V := DualPair K) (bivarJet (K := K)) _
      | left i =>
        change Fraction.Represents bivarJet
          (Fraction.of (alongLeft (A₀ i.1 i.2) (A i.1 i.2)))
          (pack (A₀ i.1 i.2) 0 (A i.1 i.2) 0)
        rw [← bivarJet_left]
        exact Fraction.represents_of (R := Bivar K) (V := DualPair K) (bivarJet (K := K)) _
      | right j =>
        change Fraction.Represents bivarJet
          (Fraction.of (alongRight (B₀ j.1 j.2) (B j.1 j.2)))
          (pack (B₀ j.1 j.2) (B j.1 j.2) 0 0)
        rw [← bivarJet_right]
        exact Fraction.represents_of (R := Bivar K) (V := DualPair K) (bivarJet (K := K)) _
      | add a b =>
        exact Fraction.represents_add (hprev a) (hprev b)
      | sub a b =>
        exact Fraction.represents_sub (hprev a) (hprev b)
      | mul a b =>
        simp only [Gate.runWith, ArithmeticCircuits.Gate.runWith, observe_mul]
        exact Fraction.represents_mul (hprev a) (hprev b)
    | div a b =>
      have hb : (prev.evalJet A₀ B₀ b).constant ≠ 0 := by
        rw [Program.evalJet_constant_eq_evalAtPoint]
        exact h.2
      exact Fraction.represents_div (hprev a) (hprev b) (isUnit_observe hb A B)
        (observe_quotient_mul _ _ hb A B)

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
    (ha : a.mixed ∈ bankSpan S) (hb : b.mixed ∈ bankSpan S)
    (h₁ : (b.left, a.right) ∈ S) (h₂ : (a.left, b.right) ∈ S) :
    (Jet.mul a b).mixed ∈ bankSpan S := by
  let U := bankSpan S
  exact U.add_mem
    (U.add_mem (U.smul_mem _ hb) (rankOne_mem_bankSpan (z := (b.left, a.right)) h₁))
    (U.add_mem (rankOne_mem_bankSpan (z := (a.left, b.right)) h₂) (U.smul_mem _ ha))

open scoped Classical in
private theorem bank_div {S : Finset (FormPair K m k p)} {a b : Jet K m k p}
    (ha : a.mixed ∈ bankSpan S) (hb : b.mixed ∈ bankSpan S)
    (h₁ : (b.left, quotientRight a b) ∈ S) (h₂ : (quotientLeft a b, b.right) ∈ S) :
    (quotient a b).mixed ∈ bankSpan S := by
  let U := bankSpan S
  exact U.smul_mem _
    (U.sub_mem (U.sub_mem (U.sub_mem ha (U.smul_mem _ hb))
      (rankOne_mem_bankSpan (z := (b.left, quotientRight a b)) h₁))
      (rankOne_mem_bankSpan (z := (quotientLeft a b, b.right)) h₂))

open scoped Classical in
private theorem insert_two_card_le (x y : FormPair K m k p) (S : Finset (FormPair K m k p)) :
    (insert x (insert y S)).card ≤ S.card + 2 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))

private theorem exists_common_bank {n : ℕ} (P : MatrixProgram K m k p n)
    (A₀ : Mat m k K) (B₀ : Mat k p K) :
    ∃ S : Finset (FormPair K m k p), S.card ≤ 2 * P.products ∧
      ∀ g, (P.evalJet A₀ B₀ g).mixed ∈ bankSpan S := by
  classical
  induction P with
  | empty =>
    exact ⟨∅, by simp [Program.products], fun g => Fin.elim0 g⟩
  | push prev gate ih =>
    obtain ⟨S, hcard, hprev⟩ := ih
    have keep {gate : Gate K (Fin m × Fin k) (Fin k × Fin p) _}
        {T : Finset (FormPair K m k p)}
        (hST : S ⊆ T) (hcount : T.card ≤ 2 * (Program.push prev gate).products)
        (hnew : ((Program.push prev gate).evalJet A₀ B₀ 0).mixed ∈ bankSpan T) :
        ∃ U : Finset (FormPair K m k p),
          U.card ≤ 2 * (Program.push prev gate).products ∧
          ∀ g, ((Program.push prev gate).evalJet A₀ B₀ g).mixed ∈ bankSpan U :=
      ⟨T, hcount, fun g => Fin.cases hnew (fun h => bankSpan_mono hST (hprev h)) g⟩
    have addTwo (x y : FormPair K m k p) :
        (insert x (insert y S)).card ≤ 2 * (prev.products + 1) := by
      have h := insert_two_card_le x y S
      omega
    cases gate with
    | basic g =>
      cases g with
      | constant a =>
        exact keep (T := S) (fun _ h => h) hcard (bankSpan S).zero_mem
      | left i =>
        exact keep (T := S) (fun _ h => h) hcard (bankSpan S).zero_mem
      | right j =>
        exact keep (T := S) (fun _ h => h) hcard (bankSpan S).zero_mem
      | add u v =>
        exact keep (T := S) (fun _ h => h) hcard ((bankSpan S).add_mem (hprev u) (hprev v))
      | sub u v =>
        exact keep (T := S) (fun _ h => h) hcard ((bankSpan S).sub_mem (hprev u) (hprev v))
      | mul u v =>
        let a := prev.evalJet A₀ B₀ u
        let b := prev.evalJet A₀ B₀ v
        let T := insert (b.left, a.right) (insert (a.left, b.right) S)
        have hST : S ⊆ T := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
        refine keep (T := T) hST (addTwo _ _) ?_
        exact bank_mul (a := a) (b := b) (bankSpan_mono hST (hprev u))
          (bankSpan_mono hST (hprev v)) (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    | div u v =>
      let a := prev.evalJet A₀ B₀ u
      let b := prev.evalJet A₀ B₀ v
      let T := insert (b.left, quotientRight a b) (insert (quotientLeft a b, b.right) S)
      have hST : S ⊆ T := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
      refine keep (T := T) hST (addTwo _ _) ?_
      exact bank_div (a := a) (b := b) (bankSpan_mono hST (hprev u))
        (bankSpan_mono hST (hprev v)) (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))

/-- All matrix outputs use the same products of linear forms. A multiplication
or division gate contributes at most two to the resulting rank bound. -/
theorem matrixProductPairing_rankAtMost_of_mixed_correct {n : ℕ}
    (P : MatrixProgram K m k p n) (out : Fin m → Fin p → Fin n)
    (A₀ : Mat m k K) (B₀ : Mat k p K)
    (correct : ∀ A B i j, (P.evalJet A₀ B₀ (out i j)).mixed A B = (A * B) i j) :
    RankAtMost (matrixProductPairing (K := K) (m := m) (n := k) (p := p))
      (2 * P.products) := by
  classical
  obtain ⟨S, hcard, hspan⟩ := exists_common_bank P A₀ B₀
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
      ∑ t, c t • Jet.rankOne (z t).1 (z t).2 = (P.evalJet A₀ B₀ (out i j)).mixed := by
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

/-- Matrix product under the two independent input translations. -/
def matrixProductAlong (A₀ A : Mat m k K) (B₀ B : Mat k p K) (i : Fin m)
    (j : Fin p) : Bivar K :=
  ∑ t : Fin k, alongLeft (A₀ i t) (A i t) * alongRight (B₀ t j) (B t j)

theorem bivarJet_matrixProductAlong_mixed (A₀ A : Mat m k K) (B₀ B : Mat k p K)
    (i : Fin m) (j : Fin p) :
    (bivarJet (matrixProductAlong A₀ A B₀ B i j)).snd.snd = (A * B) i j := by
  simp [matrixProductAlong, Matrix.mul_apply, TrivSqZeroExt.snd_sum,
    bivarJet_left, bivarJet_right, pack_mul]

/-- Symbolic correctness after clearing the program's denominators at a single
regular base point implies the rank bound for a circuit with division. -/
theorem matrixProductPairing_rankAtMost_of_symbolic_correct {n : ℕ}
    (P : MatrixProgram K m k p n) (out : Fin m → Fin p → Fin n)
    (A₀ : Mat m k K) (B₀ : Mat k p K) (regular : P.RegularAt A₀ B₀)
    (correct : ∀ A B i j, let v := P.evalRational A₀ A B₀ B (out i j)
      v.num = matrixProductAlong A₀ A B₀ B i j * v.den) :
    RankAtMost (matrixProductPairing (K := K) (m := m) (n := k) (p := p))
      (2 * P.products) := by
  apply matrixProductPairing_rankAtMost_of_mixed_correct P out A₀ B₀
  intro A B i j
  have hre := P.evalRational_represents_evalJet A₀ A B₀ B regular (out i j)
  have heq := hre.eq_of_num_eq (correct A B i j)
  exact (congrArg (fun z : DualPair K => z.snd.snd) heq).trans
    (bivarJet_matrixProductAlong_mixed A₀ A B₀ B i j)

end MatrixComplexity.ArithmeticCircuitDivision
