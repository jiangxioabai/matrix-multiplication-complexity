import MatrixComplexityLean.SeedThinTensor

/-! # A polynomial bound on the number of distinct entries of each tensor power -/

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
open DeltaRule.RectangularRankPowerProgram
variable (C : RectangularDecomposition a b a r) (l : ℕ)

theorem repeated_few (f : Fin r → Fin a × Fin b → ℝ) {K : ℕ} (hk : r*(a*b) ≤ K) :
    Colours ((l+1)^K) (repeated l f) := by
  let X := Fin r × (Fin a × Fin b)
  let z (i : X) := f i.1 i.2
  let vals (u : X → Fin (l+1)) := ∏ i, z i ^ (u i).val
  have he : Fintype.card (X → Fin (l+1)) ≤ Fintype.card (Fin ((l+1)^K)) := by
    simp only [X,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by omega) hk
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  refine ⟨Function.extend e vals (fun _ => 0),?_⟩
  intro i x
  let g (j : Fin l) : X := (words r l i j,words a l x.1 j,words b l x.2 j)
  let u : X → Fin (l+1) := fun k =>
    ⟨(Finset.univ.filter fun j => g j=k).card,
      Nat.lt_succ_of_le (by simpa using (Finset.card_le_univ (Finset.univ.filter fun j => g j=k)))⟩
  refine ⟨e u,?_⟩
  rw [e.injective.extend_apply]
  have hh := Finset.prod_fiberwise' Finset.univ g z
  simp only [Finset.prod_const] at hh
  exact hh.symm

def groups (a b r : ℕ) := r*(a*b) + r*(b*a) + r*(a*a)

theorem power_few : Few (powered C l) ((l+1)^groups a b r) := by
  unfold groups
  exact ⟨repeated_few l _ (by omega),repeated_few l _ (by omega),repeated_few l _ (by omega)⟩

def digitBook (r l : ℕ) : Book (r^l) := ⟨l,r,(words r l).toEmbedding⟩

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
