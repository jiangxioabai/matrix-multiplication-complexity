import MatrixComplexityLean.DeltaRankBlockCircuit
import MatrixComplexityLean.ArithmeticInputCode

/-!
# Recursive division-free matrix multiplication programs

The base program is a scalar product. At the next depth, each tuple index
is split into its first coordinate and its remaining tuple. A rank block
step inlines the smaller program on every rank term and reconstructs the
larger product.
-/

noncomputable section

namespace MatrixComplexity.DeltaRule.RankProductProgram

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler
open RankBlockCircuit

export ArithmeticInputCode (inputCode inputCode_value inputCode_portDepth inputCode_arithmeticCount
  inputCode_depth inputCode_divisionFree)

variable {I J K T : Type*}
  [Fintype I] [Fintype J] [Fintype K] [Fintype T]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

local notation "Coefficients" => rectangularCoefficients (I := I) (J := J) (K := K)

abbrev Input (I J K : Type*) (k : ℕ) := CallInput (Fin k → I) (Fin k → J) (Fin k → K)
abbrev Output (I K : Type*) (k : ℕ) := (Fin k → I) × (Fin k → K)

def leftMatrix {k : ℕ} (input : Input I J K k → ℝ) : Matrix (Fin k → I) (Fin k → J) ℝ :=
  fun i j => input (.inl (i, j))

def rightMatrix {k : ℕ} (input : Input I J K k → ℝ) : Matrix (Fin k → J) (Fin k → K) ℝ :=
  fun j k' => input (.inr (j, k'))

private def leftPorts (k : ℕ) (ij : I × J) :
    Matrix (Fin k → I) (Fin k → J) (Input I J K (k + 1)) :=
  fun i j => .inl (Fin.cons ij.1 i, Fin.cons ij.2 j)

private def rightPorts (k : ℕ) (jk : J × K) :
    Matrix (Fin k → J) (Fin k → K) (Input I J K (k + 1)) :=
  fun j k' => .inr (Fin.cons jk.1 j, Fin.cons jk.2 k')

private def scalarCode : Code (Input I J K 0) (Output I K 0) :=
  ((inputCode (Input I J K 0)).mulWire (.inl (Fin.elim0, Fin.elim0)) (.inr (Fin.elim0, Fin.elim0))).view
    (fun _ => none)

/-- The actual recursive circuit, with a named output wire for every
entry of the product. -/
def code (D : CoefficientDecomposition Coefficients T) :
    (k : ℕ) → Code (Input I J K k) (Output I K k)
  | 0 => scalarCode
  | k + 1 =>
    let smaller := code D k
    let c := inputCode (Input I J K (k + 1))
    let f := step D c (leftPorts k) (rightPorts k) smaller.program (fun i j => smaller.port (i, j))
    f.view (fun p => .inl ((p.1 0, p.2 0), (Fin.tail p.1, Fin.tail p.2)))

theorem code_realizes_rankProduct (D : CoefficientDecomposition Coefficients T) (k : ℕ)
    (input : Input I J K k → ℝ) (i : Fin k → I) (j : Fin k → K) :
    (code D k).value input (i, j) = rankProductAtDepth D k (leftMatrix input) (rightMatrix input) i j := by
  induction k with
  | zero =>
    have hi : i = Fin.elim0 := Subsingleton.elim _ _
    have hj : j = Fin.elim0 := Subsingleton.elim _ _
    simp [code, scalarCode, rankProductAtDepth, leftMatrix, rightMatrix, hi, hj]
  | succ k ih =>
    let smaller := code D k
    let c := inputCode (Input I J K (k + 1))
    let A : Matrix (Fin (k + 1) → I) (Fin (k + 1) → J) (Input I J K (k + 1)) := fun i j => .inl (i, j)
    let B : Matrix (Fin (k + 1) → J) (Fin (k + 1) → K) (Input I J K (k + 1)) := fun i j => .inr (i, j)
    let select := fun (i : Fin k → I) (j : Fin k → K) => smaller.port (i, j)
    have hinner (L : Matrix (Fin k → I) (Fin k → J) ℝ) (R : Matrix (Fin k → J) (Fin k → K) ℝ) :
        callValue smaller.program select L R = rankProductAtDepth D k L R := by
      ext i j
      let f : Input I J K k → ℝ := Sum.elim (fun p => L p.1 p.2) (fun p => R p.1 p.2)
      simpa only [f, leftMatrix, rightMatrix, Sum.elim_inl, Sum.elim_inr, Code.value, callValue, select]
        using! ih f i j
    have hA : readMatrix c input A = leftMatrix input := by
      ext i j
      simp [readMatrix, c, A, leftMatrix]
    have hB : readMatrix c input B = rightMatrix input := by
      ext i j
      simp [readMatrix, c, B, rightMatrix]
    simpa only [hA, hB] using! step_tuple_rankProduct D c A B smaller.program select hinner input i j

theorem code_correct (D : CoefficientDecomposition Coefficients T) (k : ℕ)
    (input : Input I J K k → ℝ) (i : Fin k → I) (j : Fin k → K) :
    (code D k).value input (i, j) = (leftMatrix input * rightMatrix input) i j := by
  rw [code_realizes_rankProduct, rankProductAtDepth_correct]

theorem code_divisionFree (D : CoefficientDecomposition Coefficients T) (k : ℕ) :
    (code D k).DivisionFree := by
  induction k with
  | zero => simp [code, scalarCode]
  | succ k ih =>
    simp only [code, Code.divisionFree_view]
    exact step_divisionFree D _ (leftPorts k) (rightPorts k) _ _ inputCode_divisionFree ih

def stepWork (I J K T : Type*) [Fintype I] [Fintype J] [Fintype K] [Fintype T] (k : ℕ) : ℕ :=
  inputWork I J K (Fin k → I) (Fin k → J) (Fin k → K) T +
    outputWork I K (Fin k → I) (Fin k → K) T

def workBound (I J K T : Type*) [Fintype I] [Fintype J] [Fintype K] [Fintype T] : ℕ → ℕ
  | 0 => 1
  | k + 1 => Fintype.card T * workBound I J K T k + stepWork I J K T k

def pairCardSum (I J K : Type*) [Fintype I] [Fintype J] [Fintype K] : ℕ :=
  Fintype.card (I × J) + Fintype.card (J × K) + Fintype.card (I × K)

theorem stepWork_eq (I J K T : Type*) [Fintype I] [Fintype J] [Fintype K] [Fintype T] (k : ℕ) :
    stepWork I J K T k = 3 * Fintype.card T *
      (Fintype.card (I × J) * Fintype.card (I × J) ^ k +
        Fintype.card (J × K) * Fintype.card (J × K) ^ k +
        Fintype.card (I × K) * Fintype.card (I × K) ^ k) := by
  simp only [stepWork, inputWork, outputWork, OutputEntry, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, mul_pow]
  ring

/-- The recurrence has at most a linear factor over the rank power
when the rank dominates the three pairs of outer block dimensions. -/
theorem workBound_le_rank_power (I J K T : Type*) [Fintype I] [Fintype J] [Fintype K] [Fintype T]
    (hIJ : Fintype.card (I × J) ≤ Fintype.card T)
    (hJK : Fintype.card (J × K) ≤ Fintype.card T)
    (hIK : Fintype.card (I × K) ≤ Fintype.card T) (k : ℕ) :
    workBound I J K T k ≤ (1 + 3 * k * pairCardSum I J K) * Fintype.card T ^ k := by
  let r := Fintype.card T
  let A := Fintype.card (I × J)
  let B := Fintype.card (J × K)
  let C := Fintype.card (I × K)
  induction k with
  | zero => simp [workBound]
  | succ k ih =>
    have hstage : stepWork I J K T k ≤ 3 * r * (A * r ^ k + B * r ^ k + C * r ^ k) := by
      rw [stepWork_eq]
      exact Nat.mul_le_mul_left (3 * r) (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hIJ k))
          (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hJK k)))
        (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hIK k)))
    calc
      workBound I J K T (k + 1) ≤
          r * ((1 + 3 * k * pairCardSum I J K) * r ^ k) +
            3 * r * (A * r ^ k + B * r ^ k + C * r ^ k) :=
        Nat.add_le_add (Nat.mul_le_mul_left r ih) hstage
      _ = (1 + 3 * (k + 1) * pairCardSum I J K) * Fintype.card T ^ (k + 1) := by
        dsimp only [r, A, B, C, pairCardSum]
        rw [pow_succ]
        ring

theorem code_arithmeticCount_le (D : CoefficientDecomposition Coefficients T) (k : ℕ) :
    (code D k).arithmeticCount ≤ workBound I J K T k := by
  induction k with
  | zero => simp [code, scalarCode, workBound, Code.mulWire, Gate.arithmeticCost]
  | succ k ih =>
    let smaller := code D k
    let c := inputCode (Input I J K (k + 1))
    let select := fun (i : Fin k → I) (j : Fin k → K) => smaller.port (i, j)
    have hs := (step_spec D c (leftPorts k) (rightPorts k) smaller.program select 0
      (fun _ _ _ => (inputCode_portDepth _).le) (fun _ _ _ => (inputCode_portDepth _).le)).2.2.2.2
    simp only [code, Code.arithmeticCount_view, workBound]
    refine hs.trans ?_
    have hi := Nat.mul_le_mul_left (Fintype.card T) ih
    simp only [c, inputCode_arithmeticCount, zero_add, stepWork]
    change Fintype.card T * smaller.program.arithmeticCount ≤ _ at hi
    omega

theorem code_arithmeticCount_le_rank_power (D : CoefficientDecomposition Coefficients T)
    (hIJ : Fintype.card (I × J) ≤ Fintype.card T)
    (hJK : Fintype.card (J × K) ≤ Fintype.card T)
    (hIK : Fintype.card (I × K) ≤ Fintype.card T) (k : ℕ) :
    (code D k).arithmeticCount ≤ (1 + 3 * k * pairCardSum I J K) * Fintype.card T ^ k :=
  (code_arithmeticCount_le D k).trans (workBound_le_rank_power I J K T hIJ hJK hIK k)

def stepDepth (I J K T : Type*) [Fintype I] [Fintype J] [Fintype K] [Fintype T] : ℕ :=
  inputDepth I J K + 1 + Nat.clog 2 (Fintype.card T)

theorem code_depth_le (D : CoefficientDecomposition Coefficients T) (k : ℕ) :
    (code D k).program.depth ≤ 1 + k * stepDepth I J K T := by
  induction k with
  | zero =>
    let c := inputCode (Input I J K 0)
    let a : Input I J K 0 := .inl (Fin.elim0, Fin.elim0)
    let b : Input I J K 0 := .inr (Fin.elim0, Fin.elim0)
    have hd : (c.mulWire a b).program.depth = max c.program.depth (max (c.portDepth a) (c.portDepth b) + 1) :=
      c.depth_append (.binary Binary.mul (c.port a) (c.port b))
    change (c.mulWire a b).program.depth ≤ _
    rw [hd]
    simp [c]
  | succ k ih =>
    let smaller := code D k
    let c := inputCode (Input I J K (k + 1))
    let select := fun (i : Fin k → I) (j : Fin k → K) => smaller.port (i, j)
    have hs := step_program_depth_le D c (leftPorts k) (rightPorts k) smaller.program select 0
      (fun _ _ _ => (inputCode_portDepth _).le) (fun _ _ _ => (inputCode_portDepth _).le)
    simp only [code, Code.depth_view, Nat.succ_mul]
    refine hs.trans ?_
    simp only [c, inputCode_depth, zero_add, max_eq_right (Nat.zero_le _), stepDepth]
    change smaller.program.depth ≤ _ at ih
    simp only [stepDepth] at ih
    omega

/-- Division-free gate-level realization and uniform bounds for every
recursion depth. -/
theorem exists_program (D : CoefficientDecomposition Coefficients T) (k : ℕ) :
    ∃ (n : ℕ) (P : Program (Input I J K k) n) (out : Output I K k → Fin n),
      P.DivisionFree ∧ P.arithmeticCount ≤ workBound I J K T k ∧
      P.depth ≤ 1 + k * stepDepth I J K T ∧
      ∀ input i j, P.eval input (out (i, j)) = (leftMatrix input * rightMatrix input) i j := by
  let c := code D k
  exact ⟨c.length, c.program, c.port, code_divisionFree D k, code_arithmeticCount_le D k,
    code_depth_le D k, code_correct D k⟩

end MatrixComplexity.DeltaRule.RankProductProgram
