import MatrixComplexityLean.SeedDecode
import MatrixComplexityLean.SeedInputCost

/-! # Zero-padded blocks and the encoded product test -/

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


structure Split (p a r : ℕ) where
  pick : Fin a → Fin r → Option (Fin p)
  cover : ∀ i, ∃ j k, pick j k = some i

def splitAt (hp : p ≤ a*r) : Split p a r where
  pick i j := if h : (finProdFinEquiv (i,j)).val < p then some ⟨_,h⟩ else none
  cover i := by
    let v : Fin (a*r) := ⟨i.val,i.isLt.trans_le hp⟩
    generalize he : finProdFinEquiv.symm v = z
    refine ⟨z.1,z.2,?_⟩
    simp [← he,v,i.isLt,Nat.mod_add_div]

variable (L : Split p a r) (M : Split q b s)
variable (x : XYZ p d q → F) (h : Fin a → ℕ) (g : Fin b → ℕ)

def readAt (x : I → F) (f : J → I) : Option J → F
  | some j => x (f j)
  | none => 0

def readTwo (x : I → F) (f : J → X → I) : Option J → Option X → F
  | some i, some j => x (f i j)
  | _, _ => 0

def blockL (i : Fin r) (k : Fin d) (u : Fin a) :=
  readAt x (fun t => .inl (.inl (t,k))) (L.pick u i)

def blockR (k : Fin d) (j : Fin s) (v : Fin b) :=
  readAt x (fun t => .inl (.inr (k,t))) (M.pick v j)

def blockC (i : Fin r) (j : Fin s) (z : Fin a × Fin b) :=
  readTwo x (fun t l => .inr (t,l)) (L.pick z.1 i) (M.pick z.2 j)

def blockErr (i : Fin r) (j : Fin s) (z : Fin a × Fin b) :=
  blockC L M x i j z - ∑ k, blockL L x i k z.1 * blockR M x k j z.2

def encL (i : Fin r) (k : Fin d) := ∑ u, (h u:F) * blockL L x i k u
def encR (k : Fin d) (j : Fin s) := ∑ v, (g v:F) * blockR M x k j v
def encC (i : Fin r) (j : Fin s) :=
  ∑ z : Fin a × Fin b, ((h z.1:F)*(g z.2:F))*blockC L M x i j z

def encode : XYZ r d s → F :=
  Sum.elim (Sum.elim (fun z => encL L x h z.1 z.2) (fun z => encR M x g z.1 z.2))
    (fun z => encC L M x h g z.1 z.2)

end Construction

end Machines

end MatrixComplexity.LimitedRandomness
