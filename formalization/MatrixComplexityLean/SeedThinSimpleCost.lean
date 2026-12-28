import MatrixComplexityLean.SeedThinOuterCost
import MatrixComplexityLean.SeedThinGroups

/-! # Implementing a real linear form by one scalar multiplication per colour -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Thin
open Construction

variable {ρ : Rules ℝ} {P : Bank ℝ I} (hc : Can.Constants P)
  {K : ℕ} [Fintype J]

def formWork (K n l : ℕ) := K * (n*(2*l+1)+1+1)

include hc in
theorem simple_cost {f : J → ℝ} (hf : Simple K l f) (g : J → Signal ℝ I)
    (hg : ∀ j, g j ∈ P) :
    Can ρ P K (formWork K (size J) l) {fun x => ∑ j, f j * g j x} := by
  obtain ⟨v,a,ha,he⟩ := hf
  let u (i : Fin K) (x) := v i * ∑ j, a i j * g j x
  have h (i : Fin K) : Can ρ P 1 (size J*(2*l+1)+1) {u i} := by
    have h₁ := linear (ρ:=ρ) hc (a i) (ha i) g hg
    simpa only [Nat.zero_add] using! (Can.get (hc (v i))).mul h₁
  have hu : (fun x => ∑ j, f j * g j x) = fun x => ∑ i, u i x := by
    funext x
    simp only [he,u,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  rw [hu]
  simpa [size,formWork] using! Can.list hc u h

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
