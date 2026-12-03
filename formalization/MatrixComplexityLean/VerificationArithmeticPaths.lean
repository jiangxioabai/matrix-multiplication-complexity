import MatrixComplexityLean.VerificationGateRegularity
import MatrixComplexityLean.VerificationSignTrace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# Freezing an arithmetic verifier path

Instructions on one path share the full list of earlier registers. A comparison
records its two register indices, which are shifted when a new gate is prepended.
The leaf program therefore computes every comparison residual on the path.
-/

namespace MatrixComplexity.MatrixProductVerification

noncomputable section

open AnalyticRank Set

inductive PathSign where
  | negative
  | zero
  | positive

def PathSign.holds : PathSign → ℝ → Prop
  | .negative, d => d < 0
  | .zero, d => d = 0
  | .positive, d => 0 < d

def PathSign.strictHolds : PathSign → ℝ → Prop
  | .negative, d => d < 0
  | .zero, _ => True
  | .positive, d => 0 < d

structure PathTest (n : ℕ) where
  left : Fin n
  right : Fin n
  sign : PathSign

def PathTest.shift {n : ℕ} (test : PathTest n) : PathTest (n + 1) :=
  ⟨test.left.succ, test.right.succ, test.sign⟩

theorem PathTest.shift_sign {n : ℕ} (test : PathTest n) : test.shift.sign = test.sign := rfl

def PathTest.difference {n : ℕ} (test : PathTest n) (values : Fin n → ℝ) : ℝ :=
  values test.left - values test.right

def PathTest.equalityPair {n : ℕ} (test : PathTest n) : Option (Fin n × Fin n) :=
  match test.sign with
  | .zero => some (test.left, test.right)
  | _ => none

private theorem pathTests_iff {n : ℕ} (values : Fin n → ℝ) (tests : List (PathTest n)) :
    (∀ test ∈ tests, test.sign.holds (test.difference values)) ↔
      (∀ test ∈ tests, test.sign.strictHolds (test.difference values)) ∧
      ∀ e ∈ tests.filterMap PathTest.equalityPair, values e.1 - values e.2 = 0 := by
  induction tests with
  | nil => simp
  | cons test tests ih =>
    simp only [List.forall_mem_cons, ih, List.filterMap_cons]
    cases test with
    | mk left right sign =>
      cases sign <;> simp [PathTest.equalityPair, PathTest.difference, PathSign.holds,
        PathSign.strictHolds] <;> tauto

private theorem shift_difference {X : Type*} {n : ℕ} (P : Program X n)
    (gate : Gate X n) (input : X → ℝ) (test : PathTest n) :
    test.shift.difference ((P.push gate).eval input) = test.difference (P.eval input) := by
  simp [PathTest.shift, PathTest.difference, Program.eval, Program.runWith]

structure ArithmeticPath (X : Type*) where
  registers : ℕ
  program : Program X registers
  tests : List (PathTest registers)

def ArithmeticPath.realized {X : Type*} (path : ArithmeticPath X) (input : X → ℝ) : Prop :=
  path.program.StandardRegularAt input ∧
    ∀ test ∈ path.tests, test.sign.holds (test.difference (path.program.eval input))

/-- A finite arithmetic decision tree over shared registers. An arithmetic
instruction appends a new register and a comparison branches on its sign.
An accepting execution is required to meet the gate domains along its path. -/
inductive ArithmeticDecisionTree (X : Type*) : ℕ → Type _
  | reject {n : ℕ} : ArithmeticDecisionTree X n
  | accept {n : ℕ} : ArithmeticDecisionTree X n
  | step {n : ℕ} (gate : Gate X n) (next : ArithmeticDecisionTree X (n + 1)) :
      ArithmeticDecisionTree X n
  | compare {n : ℕ} (left right : Fin n)
      (negative zero positive : ArithmeticDecisionTree X n) : ArithmeticDecisionTree X n

namespace ArithmeticDecisionTree

variable {X : Type*}

def accepts {n : ℕ} : ArithmeticDecisionTree X n → Program X n → (X → ℝ) → Prop
  | .reject, _, _ => False
  | .accept, P, input => P.StandardRegularAt input
  | .step gate next, P, input => next.accepts (P.push gate) input
  | .compare left right negative zero positive, P, input =>
      (P.eval input left - P.eval input right < 0 ∧ negative.accepts P input) ∨
      (P.eval input left - P.eval input right = 0 ∧ zero.accepts P input) ∨
      (0 < P.eval input left - P.eval input right ∧ positive.accepts P input)

def paths {n : ℕ} : ArithmeticDecisionTree X n →
    Program X n → List (PathTest n) → List (ArithmeticPath X)
  | .reject, _, _ => []
  | .accept, P, tests => [⟨_, P, tests⟩]
  | .step gate next, P, tests => next.paths (P.push gate) (tests.map PathTest.shift)
  | .compare l r negative zero positive, P, tests =>
      negative.paths P (⟨l, r, .negative⟩ :: tests) ++
      zero.paths P (⟨l, r, .zero⟩ :: tests) ++
      positive.paths P (⟨l, r, .positive⟩ :: tests)

/-- The worst number of nonlinear gates on any complete path. -/
def nonlinearBound {n : ℕ} : ArithmeticDecisionTree X n → ℕ
  | .reject | .accept => 0
  | .step gate next => gate.nonlinearCost + next.nonlinearBound
  | .compare _ _ negative zero positive =>
      max (max negative.nonlinearBound zero.nonlinearBound) positive.nonlinearBound

/-- The worst number of comparisons on any complete path. -/
def comparisonBound {n : ℕ} : ArithmeticDecisionTree X n → ℕ
  | .reject | .accept => 0
  | .step _ next => next.comparisonBound
  | .compare _ _ negative zero positive =>
      max (max negative.comparisonBound zero.comparisonBound) positive.comparisonBound + 1

/-- Worst-case scalar cost in the arithmetic and comparison model. Named
inputs and literal constants do not charge scalar operations. -/
def maximumCost {n : ℕ} : ArithmeticDecisionTree X n → ℕ
  | .reject | .accept => 0
  | .step gate next =>
      let charge := match gate with
        | .constant _ | .input _ => 0
        | _ => 1
      charge + next.maximumCost
  | .compare _ _ negative zero positive =>
      max (max negative.maximumCost zero.maximumCost) positive.maximumCost + 1

theorem nonlinearBound_le_maximumCost {n : ℕ} (tree : ArithmeticDecisionTree X n) :
    tree.nonlinearBound ≤ tree.maximumCost := by
  induction tree with
  | reject => exact le_rfl
  | accept => exact le_rfl
  | step gate next ih =>
    cases gate <;> simp only [maximumCost, nonlinearBound, Gate.nonlinearCost] <;> omega
  | compare _ _ neg zero pos hneg hzero hpos =>
    exact (max_le_max (max_le_max hneg hzero) hpos).trans (Nat.le_succ _)

theorem accepts_iff_exists_path {n : ℕ} (tree : ArithmeticDecisionTree X n)
    (P : Program X n) (input : X → ℝ) (tests : List (PathTest n)) :
    tree.accepts P input ∧ (∀ test ∈ tests, test.sign.holds (test.difference (P.eval input))) ↔
      ∃ path ∈ tree.paths P tests, path.realized input := by
  induction tree with
  | reject => simp [accepts, paths]
  | accept => simp [accepts, paths, ArithmeticPath.realized]
  | step gate next ih =>
    rw [accepts, paths, ← ih]
    simp only [List.forall_mem_map, shift_difference, PathTest.shift_sign]
  | compare left right negative zero positive hneg hzero hpos =>
    simp only [accepts, paths, List.mem_append, or_and_right, exists_or]
    rw [← hneg, ← hzero, ← hpos]
    simp only [List.forall_mem_cons, PathTest.difference, PathSign.holds]
    tauto

theorem path_costs {n : ℕ} (tree : ArithmeticDecisionTree X n)
    (P : Program X n) (tests : List (PathTest n)) (path : ArithmeticPath X)
    (hpath : path ∈ tree.paths P tests) :
    path.program.nonlinearCount ≤ P.nonlinearCount + tree.nonlinearBound ∧
      path.tests.length ≤ tests.length + tree.comparisonBound := by
  induction tree with
  | reject => simp [paths] at hpath
  | accept =>
    have h : path = ⟨_, P, tests⟩ := by simpa [paths] using hpath
    subst path
    simp [nonlinearBound, comparisonBound]
  | step gate next ih =>
    obtain ⟨hgate, hcomp⟩ := ih (P.push gate) (tests.map PathTest.shift) hpath
    simp only [Program.nonlinearCount, List.length_map] at hgate hcomp
    exact ⟨by simpa only [nonlinearBound, Nat.add_assoc] using hgate,
      by simpa only [comparisonBound] using hcomp⟩
  | compare left right negative zero positive hneg hzero hpos =>
    simp only [paths, List.mem_append] at hpath
    rcases hpath with (h | h) | h
    · obtain ⟨hn, hc⟩ := hneg P (⟨left, right, .negative⟩ :: tests) h
      simp only [List.length_cons] at hc
      constructor
      · have hb : negative.nonlinearBound ≤
            max (max negative.nonlinearBound zero.nonlinearBound) positive.nonlinearBound :=
          (le_max_left _ _).trans (le_max_left _ _)
        exact hn.trans (Nat.add_le_add_left hb _)
      · have hb : negative.comparisonBound ≤
            max (max negative.comparisonBound zero.comparisonBound) positive.comparisonBound :=
          (le_max_left _ _).trans (le_max_left _ _)
        simp only [comparisonBound]
        omega
    · obtain ⟨hn, hc⟩ := hzero P (⟨left, right, .zero⟩ :: tests) h
      simp only [List.length_cons] at hc
      constructor
      · have hb : zero.nonlinearBound ≤
            max (max negative.nonlinearBound zero.nonlinearBound) positive.nonlinearBound :=
          (le_max_right _ _).trans (le_max_left _ _)
        exact hn.trans (Nat.add_le_add_left hb _)
      · have hb : zero.comparisonBound ≤
            max (max negative.comparisonBound zero.comparisonBound) positive.comparisonBound :=
          (le_max_right _ _).trans (le_max_left _ _)
        simp only [comparisonBound]
        omega
    · obtain ⟨hn, hc⟩ := hpos P (⟨left, right, .positive⟩ :: tests) h
      simp only [List.length_cons] at hc
      constructor
      · have hb : positive.nonlinearBound ≤
            max (max negative.nonlinearBound zero.nonlinearBound) positive.nonlinearBound :=
          le_max_right _ _
        exact hn.trans (Nat.add_le_add_left hb _)
      · have hb : positive.comparisonBound ≤
            max (max negative.comparisonBound zero.comparisonBound) positive.comparisonBound :=
          le_max_right _ _
        simp only [comparisonBound]
        omega

end ArithmeticDecisionTree

namespace ArithmeticPath

variable {X B Z : Type*} [Fintype X] [TopologicalSpace B] [TopologicalSpace Z]

def equalities (path : ArithmeticPath X) : List (Fin path.registers × Fin path.registers) :=
  path.tests.filterMap PathTest.equalityPair

def region (path : ArithmeticPath X) (read : B × Z → X → ℝ) : Set (B × Z) :=
  {q | path.program.StandardRegularAt (read q) ∧
    ∀ test ∈ path.tests, test.sign.strictHolds (test.difference (path.program.eval (read q)))}

private theorem continuousOn_eval (path : ArithmeticPath X) (read : B × Z → X → ℝ)
    (hread : Continuous read) (g : Fin path.registers) :
    ContinuousOn (fun q => path.program.eval (read q) g)
      (read ⁻¹' {base | path.program.StandardRegularAt base}) := by
  intro q hq
  exact ((path.program.contDiffAt_eval (order := 1) (read q) hq g).continuousAt.comp
    hread.continuousAt).continuousWithinAt

theorem isOpen_region (path : ArithmeticPath X) (read : B × Z → X → ℝ)
    (hread : Continuous read) : IsOpen (path.region read) := by
  let D := read ⁻¹' {base | path.program.StandardRegularAt base}
  have hD : IsOpen D := path.program.isOpen_standardRegularAt.preimage hread
  have htest (test : PathTest path.registers) :
      IsOpen {q ∈ D | test.sign.strictHolds (test.difference (path.program.eval (read q)))} := by
    have hc : ContinuousOn (fun q => test.difference (path.program.eval (read q))) D :=
      (path.continuousOn_eval read hread test.left).sub (path.continuousOn_eval read hread test.right)
    cases test with
    | mk l r sign =>
      cases sign
      · exact hc.isOpen_inter_preimage hD isOpen_Iio
      · simpa [PathSign.strictHolds] using hD
      · exact hc.isOpen_inter_preimage hD isOpen_Ioi
  have hlist (tests : List (PathTest path.registers)) :
      IsOpen {q ∈ D | ∀ test ∈ tests, test.sign.strictHolds (test.difference (path.program.eval (read q)))} := by
    induction tests with
    | nil => simpa using hD
    | cons test tests ih =>
      convert (htest test).inter ih using 1
      ext q
      simp only [mem_ofPred_eq, List.forall_mem_cons, mem_inter_iff]
      tauto
  exact hlist path.tests

def trace (path : ArithmeticPath X) (read : B × Z → X → ℝ) (hread : Continuous read) :
    AcceptingTrace B Z where
  region := path.region read
  region_open := path.isOpen_region read hread
  equalities := path.equalities.length
  residual i q := let e := path.equalities.get i
    path.program.eval (read q) e.1 - path.program.eval (read q) e.2
  residual_continuous i :=
    let e := path.equalities.get i
    ((path.continuousOn_eval read hread e.1).sub (path.continuousOn_eval read hread e.2)).mono
      (fun _ hq => hq.1)

theorem trace_potential (path : ArithmeticPath X) (read : B × Z → X → ℝ)
    (hread : Continuous read) (q : B × Z) :
    (path.trace read hread).potential q =
      path.program.equalityPotential path.equalities (read q) := by
  unfold AcceptingTrace.potential Program.equalityPotential
  rw [← List.sum_ofFn]
  congr 1
  exact congrArg List.sum (List.ofFn_getElem_eq_map path.equalities
    (fun e => (path.program.eval (read q) e.1 - path.program.eval (read q) e.2) ^ 2))

theorem mem_trace_iff (path : ArithmeticPath X) (read : B × Z → X → ℝ)
    (hread : Continuous read) (q : B × Z) :
    q ∈ (path.trace read hread).realized ↔ path.realized (read q) := by
  have hget : (∀ i : Fin path.equalities.length, let e := path.equalities.get i
      path.program.eval (read q) e.1 - path.program.eval (read q) e.2 = 0) ↔
      ∀ e ∈ path.equalities, path.program.eval (read q) e.1 - path.program.eval (read q) e.2 = 0 := by
    constructor
    · intro h e he
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
      exact h i
    · intro h i
      exact h _ (List.get_mem _ _)
  rw [AcceptingTrace.mem_realized]
  change (path.program.StandardRegularAt (read q) ∧
      (∀ test ∈ path.tests, test.sign.strictHolds (test.difference (path.program.eval (read q))))) ∧
      (∀ i : Fin path.equalities.length, let e := path.equalities.get i
       path.program.eval (read q) e.1 - path.program.eval (read q) e.2 = 0) ↔ _
  rw [hget, ArithmeticPath.realized, pathTests_iff]
  exact and_assoc

end ArithmeticPath

/-- A correct verifier has one straight-line path that verifies the graph
locally by equalities. It retains the nonlinear and comparison budgets of
the original decision tree and all its gates are regular on the neighborhood. -/
theorem ArithmeticDecisionTree.exists_frozen_arithmetic_path
    {X B Z : Type*} [Fintype X] [TopologicalSpace B] [Nonempty B] [MetricSpace Z] [ProperSpace Z]
    (tree : ArithmeticDecisionTree X 0) (read : B × Z → X → ℝ) (hread : Continuous read)
    (target : B → Z) (htarget : Continuous target)
    (hcorrect : ∀ b z, tree.accepts .empty (read (b, z)) ↔ z = target b) :
    ∃ (path : ArithmeticPath X) (U : Set B) (K : Set Z),
      path ∈ tree.paths .empty [] ∧ path.program.nonlinearCount ≤ tree.nonlinearBound ∧
      path.tests.length ≤ tree.comparisonBound ∧ IsOpen U ∧ U.Nonempty ∧ IsCompact K ∧
      U ×ˢ K ⊆ path.region read ∧ (∀ u ∈ U, target u ∈ interior K) ∧
      (∀ u ∈ U, path.realized (read (u, target u))) ∧
      ∀ u ∈ U, ∀ z ∈ K,
        path.program.equalityPotential path.equalities (read (u, z)) = 0 ↔ z = target u := by
  classical
  let I := (tree.paths .empty []).toFinset
  let tr : I → AcceptingTrace B Z := fun i => i.val.trace read hread
  have haccept (q : B × Z) : tree.accepts .empty (read q) ↔
      ∃ path ∈ tree.paths .empty [], path.realized (read q) := by
    simpa using tree.accepts_iff_exists_path .empty (read q) []
  have hcover (b : B) : ∃ i, (b, target b) ∈ (tr i).realized := by
    obtain ⟨path, hmem, hreal⟩ := (haccept _).mp ((hcorrect b (target b)).mpr rfl)
    exact ⟨⟨path, List.mem_toFinset.mpr hmem⟩, (path.mem_trace_iff read hread _).mpr hreal⟩
  have hsound (i : I) (b : B) (z : Z) (hq : (b, z) ∈ (tr i).realized) : z = target b :=
    (hcorrect b z).mp ((haccept _).mpr ⟨i.val, List.mem_toFinset.mp i.property,
      (i.val.mem_trace_iff read hread _).mp hq⟩)
  obtain ⟨i, U, K, hU, hUne, hK, hregion, htargetK, hresidual⟩ :=
    exists_frozen_trace_product_neighborhood tr target htarget hcover hsound
  have hmem := List.mem_toFinset.mp i.property
  obtain ⟨hn, hq⟩ := tree.path_costs .empty [] i.val hmem
  refine ⟨i.val, U, K, hmem, by simpa [Program.nonlinearCount] using hn, by simpa using hq,
    hU, hUne, hK, hregion, htargetK, ?_, ?_⟩
  · intro u hu
    have hk : target u ∈ K := interior_subset (htargetK u hu)
    exact (i.val.mem_trace_iff read hread _).mp
      ⟨hregion ⟨hu, hk⟩, (hresidual u hu (target u) hk).mpr rfl⟩
  · intro u hu z hz
    have hp : (u, z) ∈ (tr i).region := hregion ⟨hu, hz⟩
    rw [← i.val.trace_potential read hread (u, z)]
    change (tr i).potential (u, z) = 0 ↔ _
    rw [AcceptingTrace.potential_eq_zero_iff _ hp, AcceptingTrace.mem_realized]
    simpa only [hp, true_and] using hresidual u hu z hz

end

end MatrixComplexity.MatrixProductVerification
