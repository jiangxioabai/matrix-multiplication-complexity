import MatrixComplexityLean.SeedCircuitField

/-! # Reusing a division-free multiplication circuit without real-part gates -/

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


def interpret (x : X → Signal F I) (p : Poly X) : Signal F I :=
  fun z => MvPolynomial.eval₂Hom (algebraMap ℝ F) (fun i => x i z) p

theorem one_gate (g : AnalyticRank.Gate X n) (hg : g.DivisionFree) (hc : Can.Constants P)
    (x : X → Signal F I) (hx : ∀ i, x i ∈ P)
    (v : Fin n → Poly X) (hv : ∀ i, interpret x (v i) ∈ P) :
    Can R P g.arithmeticCost g.arithmeticCost {interpret x (polyGate g v)} := by
  cases g with
  | unary => exact False.elim hg
  | constant a =>
    have e : interpret x (MvPolynomial.C a) = (fun _ => algebraMap ℝ F a) :=
      funext fun z => MvPolynomial.eval₂Hom_C _ _ _
    rw [polyGate,AnalyticRank.Gate.runWith,e]
    exact Can.get (hc _)
  | input i =>
    have e : interpret x (MvPolynomial.X i) = x i :=
      funext fun z => MvPolynomial.eval₂Hom_X' _ _ _
    rw [polyGate,AnalyticRank.Gate.runWith,e]
    exact Can.get (hx i)
  | add a b =>
    have e : interpret x (v a + v b) = interpret x (v a) + interpret x (v b) :=
      funext fun _ => map_add _ _ _
    rw [polyGate,AnalyticRank.Gate.runWith,e]
    exact (Can.sum2 (hv a) (hv b)).budget (Nat.zero_le _) le_rfl
  | sub a b =>
    have e : interpret x (v a - v b) = interpret x (v a) - interpret x (v b) :=
      funext fun _ => map_sub _ _ _
    rw [polyGate,AnalyticRank.Gate.runWith,e]
    exact (Can.diff2 (hv a) (hv b)).budget (Nat.zero_le _) le_rfl
  | binary op a b =>
    obtain rfl : op=Binary.mul := hg
    have e : interpret x (v a * v b) = interpret x (v a) * interpret x (v b) :=
      funext fun _ => map_mul _ _ _
    rw [polyGate,AnalyticRank.Gate.runWith,e]
    exact Can.prod2 (hv a) (hv b)

theorem rewire (D : Program X n) (h : D.DivisionFree) (hc : Can.Constants P)
    (x : X → Signal F I) (hx : ∀ i, x i ∈ P) :
    Can R P D.arithmeticCount D.arithmeticCount (range (fun i => interpret x (polys D i))) := by
  induction D with
  | empty =>
    apply Can.given
    rintro _ ⟨i,_⟩; exact Fin.elim0 i
  | push D g ih =>
    have he := one_gate (R:=R) (P:=P ∪ range (fun i => interpret x (polys D i))) g h.2 (hc.more subset_union_left) x
      (fun i => Or.inl (hx i)) (polys D) (fun i => Or.inr (mem_range_self i))
    apply ((ih h.1).after he.keep).select
    rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact Or.inr rfl
    | succ j =>
      apply Or.inl
      apply Or.inr
      exact ⟨j,by simp only [polys,Program.runWith,Fin.cons_succ]⟩

end Construction

end Machines

end MatrixComplexity.LimitedRandomness
