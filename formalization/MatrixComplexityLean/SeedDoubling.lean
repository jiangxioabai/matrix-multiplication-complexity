import MatrixComplexityLean.SeedScalarCost

/-! # Binary doubling for the two input weights and their ordinary product -/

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


namespace Can

theorem twice (hf : Can R P m n {f}) : Can R P m (n+1) {f+f} :=
  hf.thenDo (sum2 (mem_singleton _) (mem_singleton _))

theorem multiple (hc : Constants P) (hf : f ∈ P) (hk : k < 2^l) :
    Can R P 0 (2*l) {(k:F) • f} := by
  induction l generalizing k with
  | zero =>
    rw [pow_zero] at hk
    have ht : k=0 := by omega
    simpa [ht] using (get (hc 0) : Can R P 0 0 {0})
  | succ l ih =>
    rw [pow_succ] at hk
    have ht := (ih (k:=k/2) (by omega)).twice
    rcases (show k=k/2+k/2 ∨ k=k/2+k/2+1 by omega) with he|he
    · nth_rw 1 [he]
      rw [Nat.cast_add,add_smul]
      exact ht.budget le_rfl (by omega)
    nth_rw 1 [he]
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,add_smul,add_smul,one_smul]
    exact (ht.add (get hf)).budget le_rfl (by omega)

theorem weights [Fintype J] (hc : Constants P) (x : J → Signal F I)
    (hx : ∀ j, x j ∈ P) (a : J → ℕ) (ha : ∀ j, a j < 2^l) :
    Can R P 0 (size J*(2*l+1)) {fun z => ∑ j, (a j:F)*x j z} := by
  simpa only [Pi.smul_apply,smul_eq_mul,Nat.mul_zero] using
    (list (R:=R) hc (fun j => (a j:F) • x j) (fun j => multiple hc (hx j) (ha j)))

end Can

end Construction

end Machines

end MatrixComplexity.LimitedRandomness
