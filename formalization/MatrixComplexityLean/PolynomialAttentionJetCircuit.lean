import MatrixComplexityLean.VerificationReverseCompiler
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Bounded Taylor propagation for local polynomial simulation

Each source register stores the first `D + 1` coefficients of its
expansion along an affine input line. The coefficient ring can itself
contain polynomial variables. The propagation works directly on
coefficients in the line parameter, with a scalar center fixed at the
regular base point for every nonlinear instruction.
-/

namespace MatrixComplexity.ExactPolynomialAttention.JetCircuit

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler
open scoped BigOperators

noncomputable section

variable {R X : Type*} [CommRing R] [Algebra ℝ R]

/-- Coefficients of degrees zero through `D`, inclusive. -/
abbrev Coefficients (D : ℕ) (R : Type*) := Fin (D + 1) → R

def truncate (D : ℕ) (f : PowerSeries R) : Coefficients D R :=
  fun k => PowerSeries.coeff k.val f

def constant {D : ℕ} (a : R) : Coefficients D R :=
  fun k => if k.val = 0 then a else 0

def withZeroPadding {D : ℕ} (a : Coefficients D R) (k : ℕ) : R :=
  if hk : k < D + 1 then a ⟨k, hk⟩ else 0

/-- Truncated convolution. At index `k` the sum has `k + 1` terms. -/
def multiply {D : ℕ} (a b : Coefficients D R) : Coefficients D R :=
  fun k => ∑ ij ∈ Finset.antidiagonal k.val,
    withZeroPadding a ij.1 * withZeroPadding b ij.2

def power {D : ℕ} (a : Coefficients D R) : ℕ → Coefficients D R
  | 0 => constant 1
  | j + 1 => multiply (power a j) a

@[simp] theorem truncate_constant (D : ℕ) (a : R) :
    truncate D (PowerSeries.C a) = constant a := by
  funext k
  exact PowerSeries.coeff_C k.val a

@[simp] theorem truncate_add (D : ℕ) (f g : PowerSeries R) :
    truncate D (f + g) = truncate D f + truncate D g := by
  funext k
  exact map_add (PowerSeries.coeff k.val) f g

@[simp] theorem truncate_sub (D : ℕ) (f g : PowerSeries R) :
    truncate D (f - g) = truncate D f - truncate D g := by
  funext k
  exact map_sub (PowerSeries.coeff k.val) f g

theorem truncate_mul (D : ℕ) (f g : PowerSeries R) :
    truncate D (f * g) = multiply (truncate D f) (truncate D g) := by
  funext k
  change PowerSeries.coeff k.val (f * g) = _
  rw [PowerSeries.coeff_mul]
  unfold multiply
  apply Finset.sum_congr rfl
  intro ij hij
  have hs := Finset.mem_antidiagonal.mp hij
  have h₁ : ij.1 < D + 1 := by omega
  have h₂ : ij.2 < D + 1 := by omega
  simp only [withZeroPadding, dif_pos h₁, dif_pos h₂, truncate]

theorem truncate_pow (D : ℕ) (f : PowerSeries R) (j : ℕ) :
    truncate D (f ^ j) = power (truncate D f) j := by
  induction j with
  | zero =>
    rw [pow_zero, power, ← map_one (PowerSeries.C (R := R)), truncate_constant]
  | succ j ih => rw [pow_succ, power, truncate_mul, ih]

inductive Expansion
  | reciprocal
  | exp
  | log

def Expansion.fn : Expansion → ℝ → ℝ
  | .reciprocal => fun x => x⁻¹
  | .exp => Real.exp
  | .log => Real.log

/-- The coefficient of `(x - c)^j`, obtained by taking the analytic
divided difference at the fixed center `c` exactly `j` times. This
permits a uniform proof for all three scalar operations. -/
def scalar (op : Expansion) (c : ℝ) (j : ℕ) : ℝ :=
  ((Function.swap dslope c)^[j] op.fn) c

@[simp] theorem scalar_zero (op : Expansion) (c : ℝ) : scalar op c 0 = op.fn c := rfl

def scalarSeries (op : Expansion) (c : ℝ) : PowerSeries R :=
  PowerSeries.mk fun j => algebraMap ℝ R (scalar op c j)

def expand {D : ℕ} (op : Expansion) (c : ℝ) (a : Coefficients D R) : Coefficients D R :=
  fun k => ∑ j ∈ Finset.range (D + 1),
    algebraMap ℝ R (scalar op c j) * power (a - constant (algebraMap ℝ R c)) j k

/-- The corresponding full formal substitution, before truncation. -/
def expandSeries (op : Expansion) (c : ℝ) (f : PowerSeries R) : PowerSeries R :=
  (scalarSeries (R := R) op c).subst (f - PowerSeries.C (algebraMap ℝ R c))

private theorem coeff_subst_eq_sum_range (D i : ℕ) (hi : i < D + 1)
    (f h : PowerSeries R) (hh : PowerSeries.constantCoeff h = 0) :
    PowerSeries.coeff i (f.subst h) = ∑ j ∈ Finset.range (D + 1),
      PowerSeries.coeff j f * PowerSeries.coeff i (h ^ j) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hh)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro j hj
  by_contra hm
  have hjD : D + 1 ≤ j := Nat.le_of_not_gt (fun hlt => hm (Finset.mem_range.mpr hlt))
  obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr hh
  have hz : PowerSeries.coeff i (h ^ j) = 0 := by
    rw [hg, mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (not_le_of_gt (hi.trans_le hjD))]
  apply hj
  simp [hz]

theorem truncate_expandSeries (D : ℕ) (op : Expansion) (c : ℝ) (f : PowerSeries R)
    (hc : PowerSeries.constantCoeff f = algebraMap ℝ R c) :
    truncate D (expandSeries op c f) = expand op c (truncate D f) := by
  let h := f - PowerSeries.C (algebraMap ℝ R c)
  have hh : PowerSeries.constantCoeff h = 0 := by simp [h, hc]
  funext k
  change PowerSeries.coeff k.val ((scalarSeries (R := R) op c).subst h) = _
  rw [coeff_subst_eq_sum_range D k.val k.isLt _ h hh]
  unfold expand
  apply Finset.sum_congr rfl
  intro j _
  change PowerSeries.coeff j (scalarSeries op c) * truncate D (h ^ j) k =
    algebraMap ℝ R (scalar op c j) * power (truncate D f - constant (algebraMap ℝ R c)) j k
  rw [truncate_pow]
  simp only [scalarSeries, PowerSeries.coeff_mk, h, truncate_sub, truncate_constant]

theorem constantCoeff_expandSeries (op : Expansion) (c : ℝ) (f : PowerSeries R)
    (hc : PowerSeries.constantCoeff f = algebraMap ℝ R c) :
    PowerSeries.constantCoeff (expandSeries op c f) = algebraMap ℝ R (scalar op c 0) := by
  let h := f - PowerSeries.C (algebraMap ℝ R c)
  have hh : PowerSeries.constantCoeff h = 0 := by simp [h, hc]
  have h0 := coeff_subst_eq_sum_range 0 0 (Nat.zero_lt_succ 0) (scalarSeries op c) h hh
  simpa [expandSeries, h, scalarSeries, PowerSeries.coeff_zero_eq_constantCoeff] using h0

def affineSeries (b : ℝ) (x : R) : PowerSeries R :=
  PowerSeries.C (algebraMap ℝ R b) + PowerSeries.C x * PowerSeries.X

/-- The initial coefficient at degree one carries the direction. -/
def affineCoefficients (D : ℕ) (b : ℝ) (x : R) : Coefficients D R :=
  fun k => (if k.val = 0 then algebraMap ℝ R b else 0) + (if k.val = 1 then x else 0)

theorem truncate_affineSeries (D : ℕ) (b : ℝ) (x : R) :
    truncate D (affineSeries b x) = affineCoefficients D b x := by
  funext k
  simp only [affineSeries, truncate, affineCoefficients, map_add, PowerSeries.coeff_C,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  split <;> simp_all

/-- The finite coefficient rule for one source instruction. -/
def step {D n : ℕ} (b : X → ℝ) (x : X → R) (center : Fin n → ℝ)
    (v : Fin n → Coefficients D R) : Instruction X n → Coefficients D R
  | .constant c => constant (algebraMap ℝ R c)
  | .input i => affineCoefficients D (b i) (x i)
  | .add a a' => v a + v a'
  | .sub a a' => v a - v a'
  | .mul a a' => multiply (v a) (v a')
  | .div a a' => multiply (v a) (expand .reciprocal (center a') (v a'))
  | .exp a => expand .exp (center a) (v a)
  | .log a => expand .log (center a) (v a)

def stepSeries {n : ℕ} (b : X → ℝ) (x : X → R) (center : Fin n → ℝ)
    (v : Fin n → PowerSeries R) : Instruction X n → PowerSeries R
  | .constant c => PowerSeries.C (algebraMap ℝ R c)
  | .input i => affineSeries (b i) (x i)
  | .add a a' => v a + v a'
  | .sub a a' => v a - v a'
  | .mul a a' => v a * v a'
  | .div a a' => v a * expandSeries .reciprocal (center a') (v a')
  | .exp a => expandSeries .exp (center a) (v a)
  | .log a => expandSeries .log (center a) (v a)

/-- Finite gate propagation with sharing. All earlier coefficient
registers are retained when a new source gate is processed. -/
def evaluate (D : ℕ) (b : X → ℝ) (x : X → R) : {n : ℕ} → Source X n → Fin n → Coefficients D R
  | _, .empty => Fin.elim0
  | _, .push prev g =>
    let v := evaluate D b x prev
    Fin.cons (step b x (prev.toProgram.eval b) v g) v

def evaluateSeries (b : X → ℝ) (x : X → R) : {n : ℕ} → Source X n → Fin n → PowerSeries R
  | _, .empty => Fin.elim0
  | _, .push prev g =>
    let v := evaluateSeries b x prev
    Fin.cons (stepSeries b x (prev.toProgram.eval b) v g) v

private theorem toProgram_eval_zero {n : ℕ} (P : Source X n) (g : Instruction X n) (b : X → ℝ) :
    (P.push g).toProgram.eval b 0 =
      g.toGate.runWith id b (· + ·) (· - ·) Unary.value Binary.value (P.toProgram.eval b) := rfl

theorem evaluateSeries_constantCoeff {n : ℕ} (P : Source X n) (b : X → ℝ) (x : X → R) (i : Fin n) :
    PowerSeries.constantCoeff (evaluateSeries b x P i) = algebraMap ℝ R (P.toProgram.eval b i) := by
  induction P with
  | empty => exact Fin.elim0 i
  | push prev g ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    rw [toProgram_eval_zero]
    change PowerSeries.constantCoeff (stepSeries b x (prev.toProgram.eval b) (evaluateSeries b x prev) g) = _
    cases g with
    | constant c => simp [stepSeries, Instruction.toGate, Gate.runWith]
    | input j => simp [stepSeries, affineSeries, Instruction.toGate, Gate.runWith]
    | add a a' => simp [stepSeries, Instruction.toGate, Gate.runWith, ih]
    | sub a a' => simp [stepSeries, Instruction.toGate, Gate.runWith, ih]
    | mul a a' => simp [stepSeries, Instruction.toGate, Gate.runWith, Binary.mul, ih]
    | div a a' =>
      simp [stepSeries, Instruction.toGate, Gate.runWith, Binary.div, ih, constantCoeff_expandSeries,
        Expansion.fn, div_eq_mul_inv]
    | exp a =>
      simp [stepSeries, Instruction.toGate, Gate.runWith, Unary.exp, ih, constantCoeff_expandSeries, Expansion.fn]
    | log a =>
      simp [stepSeries, Instruction.toGate, Gate.runWith, Unary.log, ih, constantCoeff_expandSeries, Expansion.fn]

/-- Every stored array is the truncation of the corresponding full
formal register, including for exp, log and reciprocal expansions. -/
theorem evaluate_eq_truncate_evaluateSeries {n : ℕ} (D : ℕ) (P : Source X n)
    (b : X → ℝ) (x : X → R) (i : Fin n) :
    evaluate D b x P i = truncate D (evaluateSeries b x P i) := by
  induction P with
  | empty => exact Fin.elim0 i
  | push prev g ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    let v := evaluateSeries b x prev
    let c := prev.toProgram.eval b
    have hc (j : Fin _) : PowerSeries.constantCoeff (v j) = algebraMap ℝ R (c j) :=
      evaluateSeries_constantCoeff prev b x j
    change step b x c (evaluate D b x prev) g = truncate D (stepSeries b x c v g)
    rw [show evaluate D b x prev = fun j => truncate D (v j) from funext ih]
    cases g with
    | constant a => exact (truncate_constant D _).symm
    | input a => exact (truncate_affineSeries D _ _).symm
    | add a a' => simp [step, stepSeries]
    | sub a a' => simp [step, stepSeries]
    | mul a a' => simp [step, stepSeries, truncate_mul]
    | div a a' => simp [step, stepSeries, truncate_mul, truncate_expandSeries D _ _ _ (hc a')]
    | exp a => simp [step, stepSeries, truncate_expandSeries D _ _ _ (hc a)]
    | log a => simp [step, stepSeries, truncate_expandSeries D _ _ _ (hc a)]

/-- Summing the stored coefficients evaluates at line parameter one.
For a polynomial output of degree at most `D`, no coefficient is lost. -/
theorem sum_evaluate_eq_polynomial_at_one {n : ℕ} (D : ℕ) (P : Source X n)
    (b : X → ℝ) (x : X → R) (i : Fin n) (p : Polynomial R) (hdegree : p.natDegree ≤ D)
    (hp : evaluateSeries b x P i = (p : PowerSeries R)) :
    (∑ k, evaluate D b x P i k) = p.eval 1 := by
  have htrunc : PowerSeries.trunc (D + 1) (p : PowerSeries R) = p :=
    PowerSeries.trunc_coe_eq_self (Nat.lt_succ_of_le hdegree)
  have he := PowerSeries.eval₂_trunc_eq_sum_range (1 : R) (RingHom.id R) (D + 1) (p : PowerSeries R)
  rw [htrunc] at he
  change p.eval 1 = ∑ j ∈ Finset.range (D + 1), _ at he
  simp only [RingHom.id_apply, one_pow, mul_one] at he
  simp_rw [evaluate_eq_truncate_evaluateSeries, hp, truncate]
  rw [Fin.sum_univ_eq_sum_range (fun j => PowerSeries.coeff j (p : PowerSeries R)) (D+1)]
  exact he.symm

end

end MatrixComplexity.ExactPolynomialAttention.JetCircuit
