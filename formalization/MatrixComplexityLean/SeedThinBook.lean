import MatrixComplexityLean.SeedThinWeightSize

/-! # Coordinate lists for independently selectable interpolation axes -/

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

structure Book (n : ℕ) where
  depth : ℕ
  radix : ℕ
  key : Fin n ↪ (Fin depth → Fin radix)

namespace Book

variable (B : Book n)

abbrev Var := Fin B.depth
def capacity (m : ℕ) := (m*B.radix+1)^B.depth
def bitsAt (l : ℕ) := width l B.radix B.depth
def pinAt (i : Fin n) := pin B.key i
def vec (x : B.Var → ℝ) := weight (Function.Embedding.refl B.Var) B.key x

theorem single (i : Fin n) : B.vec (B.pinAt i) i ≠ 0 ∧ ∀ j, j ≠ i → B.vec (B.pinAt i) j = 0 :=
  Hits.diagonal _ _ (x:=B.pinAt i) (a:=i) (fun _ => rfl)

theorem short {x : B.Var → ℝ} (hx : ∀ i, Short l (x i)) (k : Fin n) :
    Short (B.bitsAt l) (B.vec x k) := by
  simpa [size,Var] using! short_weight (Function.Embedding.refl B.Var) B.key hx k

variable [Fintype I]
def limit (L : B.Var ↪ I) := profile L B.radix

theorem degree (L : B.Var ↪ I) (k : Fin n) :
    Degree (B.limit L) (fun x => B.vec (x ∘ L) k) := weight_degree L B.key k

theorem at_index (L : B.Var ↪ I) (i : B.Var) : B.limit L (L i) = B.radix := by
  simp [limit,profile,Finset.sum_apply,indicator,L.injective.eq_iff]

theorem away (L : B.Var ↪ I) {i : I} (h : ∀ j, i ≠ L j) : B.limit L i = 0 := by
  simp [limit,profile,Finset.sum_apply,indicator,h]

end Book

def inl (I J : Type) : I ↪ I⊕J := ⟨Sum.inl,Sum.inl_injective⟩
def inr (I J : Type) : J ↪ I⊕J := ⟨Sum.inr,Sum.inr_injective⟩

abbrev block (B : Book a) := B.Var ⊕ B.Var

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
