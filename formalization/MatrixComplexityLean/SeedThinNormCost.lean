import MatrixComplexityLean.SeedThinGram

/-! # Two Gram products, two inner products and one subtraction -/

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
variable {ρ : Rules ℝ} {P Q : Bank ℝ I} (hc : Can.Constants P)
  (Z : (I → ℝ) → Triple p d) (hz : LineBank Z ⊆ P)

def gramGates (p d t : ℕ) := p*p + (t+t+d*d)
def gramWork (p d t : ℕ) := p*p*2 + (t+t+d*d*2)+1

include hc hz
theorem gram_cost (hf : Fast ρ d p d m n) :
    Can ρ P (gramGates p d m) (gramWork p d n) {fun x => normTest (Z x)} := by
  let U (i : Fin p) (k : Fin d) (x) := lhs (Z x) i k
  let V (k : Fin d) (j : Fin p) (x) := rhs (Z x) k j
  let W (i : Zed p p) (x) := claim (Z x) i
  have hu (i k) : U i k ∈ P := hz ⟨.inl (.inl (i,k)),rfl⟩
  have hv (k j) : V k j ∈ P := hz ⟨.inl (.inr (k,j)),rfl⟩
  have hw (i) : W i ∈ P := hz ⟨.inr i,rfl⟩
  have ht := (hf _ hc (Function.swap U) U (fun k i => hu i k) hu).pair
    (hf _ hc V (Function.swap V) hv (fun i k => hv k i))
  have hh : Can ρ P (m+m+size (Zed d d)) (n+n+size (Zed d d)*2)
      {fun x => dp (gramL (Z x)) (gramR (Z x))} := by
    apply ht.after
    exact Can.dot (hc.more subset_union_left) (fun j x => gramL (Z x) j)
      (fun j x => gramR (Z x) j) (fun j => Or.inr (Or.inl ⟨j,rfl⟩))
      (fun j => Or.inr (Or.inr ⟨j,rfl⟩))
  have he := (Can.dot hc W W hw hw).sub hh
  simp only [normTest,gram]
  simpa [gramGates,gramWork,size,Zed] using! he

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
