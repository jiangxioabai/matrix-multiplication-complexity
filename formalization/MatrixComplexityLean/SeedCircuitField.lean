import MatrixComplexityLean.SeedFast
import Mathlib.Algebra.MvPolynomial.Funext

/-! # A division-free product identity transfers to any real field extension -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Construction
variable [RCLike F] {R : Rules F} {P Q B C : Bank F I} {f g : Signal F I}
  {out : (I → F) → Bill} {u₁ u₂ v₁ v₂ : ℕ}


abbrev Poly (I : Type) := MvPolynomial I ℝ

def polyGate (g : AnalyticRank.Gate I n) (v : Fin n → Poly I) :=
  g.runWith MvPolynomial.C MvPolynomial.X (· + ·) (· - ·)
    (fun _ x => x) (fun _ x y => x*y) v

def polys (D : Program I n) : Fin n → Poly I :=
  D.runWith MvPolynomial.C MvPolynomial.X (· + ·) (· - ·)
    (fun _ x => x) (fun _ x y => x*y)

theorem polys_real (D : Program I n) (h : D.DivisionFree) (x : I → ℝ) (i : Fin n) :
    MvPolynomial.eval x (polys D i) = D.eval x i := by
  induction D with
  | empty => exact Fin.elim0 i
  | push D g ih =>
    cases i using Fin.cases with
    | zero =>
      change MvPolynomial.eval x (polyGate g (polys D)) =
        g.runWith id x (· + ·) (· - ·) Unary.value Binary.value (D.eval x)
      have hg := h.2
      cases g with
      | unary => exact False.elim hg
      | binary op a b =>
        obtain rfl : op=Binary.mul := hg
        simp only [polyGate,AnalyticRank.Gate.runWith,map_mul,ih h.1]
        rfl
      | _ => simp [polyGate,AnalyticRank.Gate.runWith,ih h.1]
    | succ i =>
      simpa only [polys,Program.eval,Program.runWith,Fin.cons_succ] using ih h.1 i

def polyProduct (z : X × Z) [Fintype Y] : Poly (ProductIn X Y Z) :=
  ∑ i, MvPolynomial.X (.inl (z.1,i)) * MvPolynomial.X (.inr (i,z.2))

theorem matrix_poly [Fintype Y] (c : Code (ProductIn X Y Z) (X × Z)) (h : c.DivisionFree)
    (hc : ∀ x, c.value x = matrixMap X Y Z x) (z : X × Z) :
    polys c.program (c.port z) = polyProduct z := by
  apply MvPolynomial.funext
  intro x
  rw [polys_real _ h]
  exact (congrFun (hc x) z).trans (by simp [matrixMap,polyProduct])

end Construction

end Machines

end MatrixComplexity.LimitedRandomness
