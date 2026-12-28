import MatrixComplexityLean.SeedWindowGerms
import MatrixComplexityLean.SeedWindowCount

/-! # The interpolation tests and their entire extensions -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Continuation
open Construction
open Holomorphic Deck
local notation "ι" => RingHom.id ℂ
variable [Fintype A] {D : Deck A ℝ p d q} {u : XY p d q → ℝ} {c : ℝ}
variable (L : Split p a r) (M : Split q b s)

variable (h : Fin a → ℕ) (g : Fin b → ℕ)

theorem cell (i : Option (Fin p)) (j : Option (Fin q)) (x : XYZ p d q → ℂ) :
    AnalyticAt ℂ (fun z : XYZ p d q → ℂ => readTwo (errorOf z) Prod.mk i j) x := by
  cases i with
  | none => exact analyticAt_const
  | some i =>
    cases j with
    | none => exact analyticAt_const
    | some j =>
      exact (analytic_proj (.inr (i,j)) x).fun_sub (Finset.analyticAt_fun_sum Finset.univ
        fun k _ => (analytic_proj (.inl (.inl (i,k))) x).fun_mul
          (analytic_proj (.inl (.inr (k,j))) x))

theorem entire (x : XYZ p d q → ℂ) (z : Zed r s) :
    AnalyticAt ℂ (fun v : XYZ p d q → ℂ => errorOf (encode L M v h g) z) x := by
  obtain ⟨i,j⟩ := z
  simp_rw [error_formula,error_read]
  exact Finset.analyticAt_fun_sum Finset.univ fun _ _ =>
    analyticAt_const.fun_mul (cell _ _ _)

theorem lift_cell (x : XYZ p d q → ℝ) (i : Option (Fin p)) (j : Option (Fin q)) :
    readTwo (errorOf (embed x)) Prod.mk i j =
      Complex.ofReal (readTwo (errorOf x) Prod.mk i j) := by
  cases i <;> cases j <;> simp [readTwo,errorOf,embed,claim,factors,prodVal]

theorem lifted (x : XYZ p d q → ℝ) :
    Correct (encode L M (embed x) h g) ↔ Correct (encode L M x h g) := by
  rw [error_zero,error_zero,funext_iff,funext_iff]
  refine forall_congr' ?_
  rintro ⟨i,j⟩
  rw [error_formula,error_formula,Pi.zero_apply,Pi.zero_apply]
  simp_rw [error_read,lift_cell]
  rw [← Complex.ofReal_eq_zero]
  simp

end Continuation

end Machines

end MatrixComplexity.LimitedRandomness
