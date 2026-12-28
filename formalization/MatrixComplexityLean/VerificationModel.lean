import MatrixComplexityLean.VerificationArithmeticPaths
import MatrixComplexityLean.VerificationReverseCompiler
import MatrixComplexityLean.VerificationDefinableArithmetic

/-!
# Accounting for reachable executions

The two models differ only in their unary primitives. Totality checks
both accepting and rejecting executions. Worst-case bounds below are
over actual inputs, so even unreachable expensive branches are harmless.
-/
namespace MatrixComplexity.MatrixProductVerification
open AnalyticRank Set
variable {X : Type*}

theorem AnalyticRank.Program.nonlinear_le_work {n : ℕ} (P : Program X n) :
    P.nonlinearCount ≤ P.arithmeticCount := by
  induction P with
  | empty => rfl
  | push prev g ih =>
    cases g <;> simp only [Program.nonlinearCount,Program.arithmeticCount,
      Gate.nonlinearCost,Gate.arithmeticCost] <;> omega

def ArithmeticPath.work (P : ArithmeticPath X) := P.program.arithmeticCount + P.tests.length

inductive VerifierModel
  | arithmetic
  | expLog

def VerifierModel.primitives : VerifierModel → Set Unary
  | .arithmetic => ∅
  | .expLog => {Unary.exp,Unary.log}

namespace ArithmeticDecisionTree

def allPaths {n : ℕ} : ArithmeticDecisionTree X n →
    Program X n → List (PathTest n) → List (ArithmeticPath X)
  | .reject, P, tests | .accept, P, tests => [⟨_,P,tests⟩]
  | .step gate next, P, tests => next.allPaths (P.push gate) (tests.map PathTest.shift)
  | .compare l r neg zero pos, P, tests =>
      neg.allPaths P (⟨l,r,.negative⟩ :: tests) ++
      zero.allPaths P (⟨l,r,.zero⟩ :: tests) ++
      pos.allPaths P (⟨l,r,.positive⟩ :: tests)

theorem mem_allPaths {n : ℕ} (tree : ArithmeticDecisionTree X n) (P : Program X n)
    (tests : List (PathTest n)) (p : ArithmeticPath X)
    (hp : p ∈ tree.paths P tests) : p ∈ tree.allPaths P tests := by
  induction tree with
  | reject => simp [paths] at hp
  | accept => exact hp
  | step g next ih => exact ih _ _ hp
  | compare l r neg zero pos hn hz hp' =>
    simp only [paths,allPaths,List.mem_append] at hp ⊢
    exact Or.imp (Or.imp (hn _ _) (hz _ _)) (hp' _ _) hp

/-- Every input takes a legal, defined path to a verdict. -/
def Legal (T : ArithmeticDecisionTree X 0) (M : VerifierModel) : Prop :=
  (∀ p ∈ T.allPaths .empty [], p.program.UsesPrimitives univ M.primitives) ∧
  ∀ q, ∃ p ∈ T.allPaths .empty [], p.realized q

def Bounds (T : ArithmeticDecisionTree X 0) (measure : ArithmeticPath X → ℕ) (k : ℕ) : Prop :=
  ∀ p ∈ T.allPaths .empty [], ∀ q, p.realized q → measure p ≤ k

theorem allPaths_cost {n : ℕ} (tree : ArithmeticDecisionTree X n) (P : Program X n)
    (tests : List (PathTest n)) (p : ArithmeticPath X)
    (hp : p ∈ tree.allPaths P tests) :
    p.work ≤ P.arithmeticCount + tests.length + tree.maximumCost ∧
      p.tests.length ≤ tests.length + tree.comparisonBound := by
  induction tree with
  | reject | accept =>
    simp only [allPaths,List.mem_singleton] at hp
    subst p
    simp [ArithmeticPath.work,maximumCost,comparisonBound]
  | step g next ih =>
    have h := ih (P.push g) (tests.map PathTest.shift) hp
    cases g <;> simp only [maximumCost,comparisonBound,Program.arithmeticCount,
      Gate.arithmeticCost,List.length_map] at h ⊢ <;> omega
  | compare l r neg zero pos hn hz hp' =>
    simp only [allPaths,List.mem_append] at hp
    simp only [maximumCost,comparisonBound]
    rcases hp with (h | h) | h
    · have hc := hn P (⟨l,r,.negative⟩ :: tests) h
      simp only [List.length_cons] at hc
      omega
    · have hc := hz P (⟨l,r,.zero⟩ :: tests) h
      simp only [List.length_cons] at hc
      omega
    · have hc := hp' P (⟨l,r,.positive⟩ :: tests) h
      simp only [List.length_cons] at hc
      omega

theorem bounds_work (T : ArithmeticDecisionTree X 0) :
    T.Bounds ArithmeticPath.work T.maximumCost := by
  intro p hp _ _
  simpa [Program.arithmeticCount] using (T.allPaths_cost _ _ _ hp).1

theorem bounds_comparisons (T : ArithmeticDecisionTree X 0) :
    T.Bounds (fun p => p.tests.length) T.comparisonBound := by
  intro p hp _ _
  simpa using (T.allPaths_cost _ _ _ hp).2

end ArithmeticDecisionTree
end MatrixComplexity.MatrixProductVerification
