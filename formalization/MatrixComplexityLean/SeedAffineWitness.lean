import MatrixComplexityLean.SeedLinearTests
import MatrixComplexityLean.SeedMatching

/-! # An affine family with perfect completeness realizes both cost budgets -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Rates
open Deck Construction Real DeltaRule.RectangularRankPowerProgram
variable {F : Type} [RCLike F] {R : Rules F} {e : ℕ → Setup}
    {P D Q H X Y Z K G B : ℝ}
    {u : Use} {b : Risk}


abbrev Model := realRules false
abbrev ClassOfTests := ∀ z : Setup, Trials z ℝ → Prop
def Plan (z : Setup) (A : Trials z ℝ) (m n : ℕ) :=
  Valid Model A (uniform _) 1 z.ε ∧ Budget A m ∧ ∀ i x, (A i x).work ≤ n
def Both (T : ClassOfTests) (e : ℕ → Setup) (G X : ℝ) :=
  ∃ g t, NatUpper g G ∧ NatUpper t X ∧ ∀ᶠ n in atTop,
    ∃ A, T (e n) A ∧ Plan (e n) A (g n) (t n)

def InClass (T : ClassOfTests) (e : ℕ → Setup) (u : Use) (b : Risk) (X : ℝ) :=
  ∃ f, Admissible f X ∧ ∀ᶠ n in atTop,
    ∃ A, T (e n) A ∧ Valid Model A (uniform _) (e n).c (e n).ε ∧
      Bounded (e n) ℝ A u b (f n)

def linearClass : ClassOfTests := fun _ => Deck.Affine Model
def sliceClass : ClassOfTests := fun z A => Sliced Model A z.need

theorem affine_plan (z : Setup) : ∃ A, linearClass z A ∧ Plan z A z.rankWork z.total := by
  let L := splitAt (padded z.hp z.hq z.hk).1
  let M := splitAt (padded z.hq z.hp z.hk).1
  have hk : pieces z.p z.q z.need * pieces z.q z.p z.need ≤ threshold (size (Fin z.s)) z.ε := by
    simpa [size,Setup.need] using pieces_fit z.hp z.hq z.hk
  obtain ⟨N⟩ := has_nodes (Fin z.s × Fin 1)
  choose A ha he using fun i => verify L M N i (fast_provided Model (rectWork_spec z.rows z.d z.cols))
  have hv : Valid Model A (uniform _) 1 z.ε := by
    refine ⟨ha,?_,?_⟩
    · intro x hx
      rw [← (uniform (Fin z.s)).all]
      exact Law.mono _ fun i _ =>
        (Deck.mem _ _).mpr ((he i x).1.mpr (passes_correct L M N i hx))
    intro x hx
    by_contra! h
    exact hx (detects L M N (accept A x)
      (fun i hi => (he i x).1.mp ((Deck.mem _ _).mp hi))
      (by rw [one_mul]; exact hk.trans ((Deck.cut z.he _).mp h)))
  exact ⟨A,passes_affine L M N rfl hv (fun i x => (he i x).1),hv,
    fun i x => by simpa using! (he i x).2.1,
    fun i x => by simpa [cost,size] using! (he i x).2.2⟩

end Rates

end Machines

end MatrixComplexity.LimitedRandomness
