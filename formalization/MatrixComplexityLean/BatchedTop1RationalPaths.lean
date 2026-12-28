import MatrixComplexityLean.ArithmeticCircuitDivision
import MatrixComplexityLean.BatchedTop1RationalReflection
import Mathlib.Tactic.NormNum

/-!
# Rational functions of the registers on an arithmetic path

The actual program is evaluated in uncancelled polynomial fractions. The
denominator of a quotient includes the numerator of its divisor, so
nonvanishing of all register denominators exactly characterizes regularity.
An actual regular execution proves that the symbolic denominators are
nonzero polynomials, enabling uniform reflected-path certificates.
-/

noncomputable section

namespace MatrixComplexity.BatchedTop1

open ArithmeticCircuitDivision (Fraction)
open Filter MatrixProductVerification MatrixProductVerification.AnalyticRank SignType
open scoped BigOperators Topology

variable {X L : Type*} {n : ℕ}

abbrev SlackFraction (L : Type*) := Fraction (MvPolynomial L ℝ)

def polynomialInputValue (chart : X → MvPolynomial L ℝ) (slack : L → ℝ) : X → ℝ :=
  fun x => MvPolynomial.eval slack (chart x)

/-- The gates allowed on the paper's rational arithmetic paths. -/
def IsRationalGate : Gate X n → Prop
  | .unary _ _ => False
  | .binary op _ _ => op = Binary.mul ∨ op = Binary.div
  | _ => True

def IsRationalProgram : {n : ℕ} → Program X n → Prop
  | _, .empty => True
  | _, .push prev gate => IsRationalProgram prev ∧ IsRationalGate gate

def IsRationalDecisionTree : {n : ℕ} → ArithmeticDecisionTree X n → Prop
  | _, .reject | _, .accept => True
  | _, .step gate next => IsRationalGate gate ∧ IsRationalDecisionTree next
  | _, .compare _ _ negative equalCase positive =>
    (IsRationalDecisionTree negative ∧ IsRationalDecisionTree equalCase) ∧ IsRationalDecisionTree positive

theorem rationalProgram_of_mem_rationalTree_path (tree : ArithmeticDecisionTree X n) :
    IsRationalDecisionTree tree → ∀ (prior : Program X n), IsRationalProgram prior →
    ∀ (tests : List (PathTest n)) (path : ArithmeticPath X), path ∈ tree.paths prior tests →
    IsRationalProgram path.program := by
  induction tree with
  | reject =>
    intro _ _ _ _ _ hpath
    simp [ArithmeticDecisionTree.paths] at hpath
  | accept =>
    intro _ prior hprefix tests path hpath
    have heq : path = ⟨_, prior, tests⟩ := by simpa [ArithmeticDecisionTree.paths] using hpath
    subst path
    exact hprefix
  | step gate next ih =>
    intro htree prior hprefix tests path hpath
    exact ih htree.2 (prior.push gate) ⟨hprefix, htree.1⟩ (tests.map PathTest.shift) path hpath
  | compare left right negative zero positive ihNeg ihZero ihPos =>
    intro htree prior hprefix tests path hpath
    simp only [ArithmeticDecisionTree.paths, List.mem_append] at hpath
    rcases hpath with (h | h) | h
    · exact ihNeg htree.1.1 prior hprefix (⟨left, right, .negative⟩ :: tests) path h
    · exact ihZero htree.1.2 prior hprefix (⟨left, right, .zero⟩ :: tests) path h
    · exact ihPos htree.2 prior hprefix (⟨left, right, .positive⟩ :: tests) path h

private theorem binary_mul_ne_div : Binary.mul ≠ Binary.div := by
  intro h
  have hv := congrArg (fun op : Binary => op.value 1 2) h
  norm_num [Binary.mul, Binary.div] at hv

open scoped Classical in
private def rationalBinary (op : Binary) : SlackFraction L → SlackFraction L → SlackFraction L :=
  if op = Binary.div then Fraction.div else Fraction.mul

@[simp] private theorem rationalBinary_mul :
    (rationalBinary Binary.mul : SlackFraction L → SlackFraction L → SlackFraction L) = Fraction.mul := by
  simp [rationalBinary, binary_mul_ne_div]

@[simp] private theorem rationalBinary_div :
    (rationalBinary Binary.div : SlackFraction L → SlackFraction L → SlackFraction L) = Fraction.div := by
  simp [rationalBinary]

private def rationalGate (chart : X → MvPolynomial L ℝ) (gate : Gate X n)
    (history : Fin n → SlackFraction L) : SlackFraction L :=
  gate.runWith (fun c => Fraction.of (MvPolynomial.C c)) (fun x => Fraction.of (chart x))
    Fraction.add Fraction.sub (fun _ _ => Fraction.of 0) rationalBinary history

/-- Symbolic numerators and denominators in the same register order as `Program.eval`. -/
def rationalRegisters (chart : X → MvPolynomial L ℝ) : {n : ℕ} → Program X n → Fin n → SlackFraction L
  | _, .empty => Fin.elim0
  | _, .push prev gate =>
    Fin.cons (rationalGate chart gate (rationalRegisters chart prev)) (rationalRegisters chart prev)

/-- At every regular execution, each symbolic fraction has nonzero
evaluated denominator and computes the corresponding real register. -/
theorem rationalRegister_represents (chart : X → MvPolynomial L ℝ) (P : Program X n)
    (slack : L → ℝ) (hr : IsRationalProgram P)
    (hregular : P.StandardRegularAt (polynomialInputValue chart slack)) (i : Fin n) :
    Fraction.Represents (MvPolynomial.eval slack) (rationalRegisters chart P i)
      (P.eval (polynomialInputValue chart slack) i) := by
  induction P with
  | empty => exact Fin.elim0 i
  | push prev gate ih =>
    have hprev := ih hr.1 hregular.1
    refine Fin.cases ?_ hprev i
    simp only [rationalRegisters, Program.eval, Program.runWith, Fin.cons_zero]
    cases gate with
    | constant c =>
      simpa only [rationalGate, Gate.runWith, MvPolynomial.eval_C, id_eq] using
        Fraction.represents_of (MvPolynomial.eval slack) (MvPolynomial.C c)
    | input x => exact Fraction.represents_of (MvPolynomial.eval slack) (chart x)
    | add a b => exact Fraction.represents_add (hprev a) (hprev b)
    | sub a b => exact Fraction.represents_sub (hprev a) (hprev b)
    | unary _ _ => exact False.elim hr.2
    | binary op a b =>
      rcases (show op = Binary.mul ∨ op = Binary.div from hr.2) with rfl | rfl
      · simpa only [rationalGate, Gate.runWith, rationalBinary_mul ] using!
          Fraction.represents_mul (hprev a) (hprev b)
      · have hlegal : prev.eval (polynomialInputValue chart slack) b ≠ 0 := by
          rcases (show Binary.div = Binary.mul ∨ (Binary.div = Binary.div ∧
              prev.eval (polynomialInputValue chart slack) b ≠ 0) from hregular.2) with h | h
          · exact (binary_mul_ne_div h.symm).elim
          · exact h.2
        simpa only [rationalGate, Gate.runWith, rationalBinary_div ] using!
          Fraction.represents_div (hprev a) (hprev b) (isUnit_iff_ne_zero.mpr hlegal)
            (div_mul_cancel₀ (prev.eval (polynomialInputValue chart slack) a) hlegal)

/-- Conversely, nonvanishing of all the symbolic register denominators
ensures that every division instruction in the actual program is legal. -/
theorem standardRegularAt_of_rationalRegister_den_ne_zero (chart : X → MvPolynomial L ℝ)
    (P : Program X n) (slack : L → ℝ) (hr : IsRationalProgram P)
    (hden : ∀ i, MvPolynomial.eval slack (rationalRegisters chart P i).den ≠ 0) :
    P.StandardRegularAt (polynomialInputValue chart slack) := by
  induction P with
  | empty => trivial
  | push prev gate ih =>
    have hprevDen (i : Fin _) : MvPolynomial.eval slack (rationalRegisters chart prev i).den ≠ 0 := by
      simpa only [rationalRegisters, Fin.cons_succ] using hden i.succ
    have hprev := ih hr.1 hprevDen
    refine ⟨hprev, ?_⟩
    cases gate with
    | constant _ | input _ | add _ _ | sub _ _ => trivial
    | unary _ _ => exact False.elim hr.2
    | binary op a b =>
      rcases (show op = Binary.mul ∨ op = Binary.div from hr.2) with rfl | rfl
      · exact Or.inl rfl
      · refine Or.inr ⟨rfl, ?_⟩
        have hn : MvPolynomial.eval slack (rationalRegisters chart prev b).num ≠ 0 := by
          intro hz
          apply hden 0
          simp only [rationalRegisters, Fin.cons_zero, rationalGate, Gate.runWith,
            rationalBinary_div, Fraction.div, map_mul, hz, mul_zero]
        have hrep := rationalRegister_represents chart prev slack hr.1 hprev b
        intro hz
        apply hn
        simpa only [hz, zero_mul] using hrep.2.symm

theorem standardRegularAt_iff_rationalRegister_den_ne_zero (chart : X → MvPolynomial L ℝ)
    (P : Program X n) (slack : L → ℝ) (hr : IsRationalProgram P) :
    P.StandardRegularAt (polynomialInputValue chart slack) ↔
      ∀ i, MvPolynomial.eval slack (rationalRegisters chart P i).den ≠ 0 :=
  ⟨fun h i => isUnit_iff_ne_zero.mp (rationalRegister_represents chart P slack hr h i).1,
    standardRegularAt_of_rationalRegister_den_ne_zero chart P slack hr⟩

def rationalPathTest (chart : X → MvPolynomial L ℝ) (path : ArithmeticPath X)
    (i : Fin path.tests.length) : SlackFraction L :=
  let test := path.tests.get i
  Fraction.sub (rationalRegisters chart path.program test.left) (rationalRegisters chart path.program test.right)

theorem rationalPathTest_represents (chart : X → MvPolynomial L ℝ) (path : ArithmeticPath X)
    (slack : L → ℝ) (hr : IsRationalProgram path.program)
    (hregular : path.program.StandardRegularAt (polynomialInputValue chart slack)) (i : Fin path.tests.length) :
    Fraction.Represents (MvPolynomial.eval slack) (rationalPathTest chart path i)
      ((path.tests.get i).difference (path.program.eval (polynomialInputValue chart slack))) :=
  Fraction.represents_sub (rationalRegister_represents chart path.program slack hr hregular (path.tests.get i).left)
    (rationalRegister_represents chart path.program slack hr hregular (path.tests.get i).right)

abbrev RationalPathIndex (path : ArithmeticPath X) := Fin path.registers ⊕ Fin path.tests.length

def rationalPathFraction (chart : X → MvPolynomial L ℝ) (path : ArithmeticPath X) :
    RationalPathIndex path → SlackFraction L
  | .inl i => rationalRegisters chart path.program i
  | .inr i => rationalPathTest chart path i

theorem rationalPathFraction_den_ne_zero (chart : X → MvPolynomial L ℝ) (path : ArithmeticPath X)
    (slack : L → ℝ) (hr : IsRationalProgram path.program)
    (hregular : path.program.StandardRegularAt (polynomialInputValue chart slack))
    (i : RationalPathIndex path) : (rationalPathFraction chart path i).den ≠ 0 := by
  have hden : MvPolynomial.eval slack (rationalPathFraction chart path i).den ≠ 0 := by
    cases i with
    | inl j => exact isUnit_iff_ne_zero.mp (rationalRegister_represents chart path.program slack hr hregular j).1
    | inr j => exact isUnit_iff_ne_zero.mp (rationalPathTest_represents chart path slack hr hregular j).1
  intro hzero
  exact hden (by rw [hzero, map_zero])

/-- One regular execution of a rational path suffices to make all of its
register and comparison fractions valid on a single reflected positive
slack curve. Each comparison is invariant on the kernel of its parity row. -/
theorem exists_rationalPath_reflections [Fintype L] (chart : X → MvPolynomial L ℝ) (path : ArithmeticPath X)
    (hr : IsRationalProgram path.program) (witness : L → ℝ)
    (hregular : path.program.StandardRegularAt (polynomialInputValue chart witness)) :
    ∃ (weight : L → ℕ) (row : Fin path.tests.length → L → ZMod 2), (∀ j, 0 < weight j) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ flip : L → ZMod 2,
        path.program.StandardRegularAt (polynomialInputValue chart (reflectedPowerSlack weight flip t)) ∧
        ∀ i : Fin path.tests.length, (∑ j, row i j * flip j) = 0 →
          sign ((path.tests.get i).difference
            (path.program.eval (polynomialInputValue chart (reflectedPowerSlack weight flip t)))) =
            sign ((path.tests.get i).difference
              (path.program.eval (polynomialInputValue chart (reflectedPowerSlack weight 0 t)))) := by
  let numerator := fun i => (rationalPathFraction chart path i).num
  let denominator := fun i => (rationalPathFraction chart path i).den
  obtain ⟨weight, rows, hpos, _, hfamily⟩ := exists_finite_rationalReflections numerator denominator
    (rationalPathFraction_den_ne_zero chart path witness hr hregular)
  refine ⟨weight, fun i => rows (.inr i), hpos, hfamily.mono fun t hfrac => ?_⟩
  have hReg (flip : L → ZMod 2) :
      path.program.StandardRegularAt (polynomialInputValue chart (reflectedPowerSlack weight flip t)) :=
    standardRegularAt_of_rationalRegister_den_ne_zero chart path.program _ hr (fun i => (hfrac (.inl i) flip).1)
  have hTestEval (flip : L → ZMod 2) (i : Fin path.tests.length) :
      reflectedFractionValue (numerator (.inr i)) (denominator (.inr i)) weight flip t =
        (path.tests.get i).difference (path.program.eval (polynomialInputValue chart (reflectedPowerSlack weight flip t))) :=
    (div_eq_iff (hfrac (.inr i) flip).1).mpr
      (rationalPathTest_represents chart path _ hr (hReg flip) i).2.symm
  intro flip
  refine ⟨hReg flip, fun i hkernel => ?_⟩
  rw [← hTestEval flip i, ← hTestEval 0 i]
  exact (hfrac (.inr i) flip).2.2 hkernel

/-- For fixed operands, the actual padded input coordinates are affine
polynomials in the proposed product slack `S`, with claim `AB + S`. -/
def paddedTop1SlackPolynomials {m n : ℕ} (rowPad candidatePad extra : ℕ)
    (A : Fin m → Fin n → ℝ) (B : Fin n → Fin n → ℝ) :
    PaddedTop1Coordinate m n rowPad candidatePad extra → MvPolynomial (Fin m × Fin n) ℝ
  | .inl (row, feature) => Fin.addCases
      (fun i => Sum.elim (fun j => MvPolynomial.C (A i j))
        (Sum.elim (fun j => MvPolynomial.C (matMul A B i j) + MvPolynomial.X (i, j)) (fun _ => 0)) feature)
      (fun _ => 0) row
  | .inr (candidate, feature) => MvPolynomial.C (paddedCandidates candidatePad extra B candidate feature)

theorem polynomialInputValue_paddedTop1SlackPolynomials {m n : ℕ} (rowPad candidatePad extra : ℕ)
    (A : Fin m → Fin n → ℝ) (B : Fin n → Fin n → ℝ) (slack : Fin m × Fin n → ℝ) :
    polynomialInputValue (paddedTop1SlackPolynomials rowPad candidatePad extra A B) slack =
      paddedTop1ClaimInput rowPad candidatePad extra A B (matrixClaimCorner A B + slack) := by
  funext input
  rcases input with ⟨row, feature⟩ | ⟨candidate, feature⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) row
    · rcases feature with j | j
      · simp [polynomialInputValue, paddedTop1SlackPolynomials, paddedTop1ClaimInput, paddedQueries,
          Fin.addCases_left, padFeature, queryVector]
      · rcases j with j | j
        · simp [polynomialInputValue, paddedTop1SlackPolynomials, paddedTop1ClaimInput, paddedQueries,
            Fin.addCases_left, padFeature, queryVector, matrixClaimCorner]
        · simp [polynomialInputValue, paddedTop1SlackPolynomials, paddedTop1ClaimInput, paddedQueries,
            Fin.addCases_left, padFeature]
    · simp [polynomialInputValue, paddedTop1SlackPolynomials, paddedTop1ClaimInput, paddedQueries,
        Fin.addCases_right]
  · simp [polynomialInputValue, paddedTop1SlackPolynomials, paddedTop1ClaimInput]

end MatrixComplexity.BatchedTop1
