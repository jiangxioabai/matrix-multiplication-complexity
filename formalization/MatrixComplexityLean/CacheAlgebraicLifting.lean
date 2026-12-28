import MatrixComplexityLean.TransformerCacheExponentialDensity
import MatrixComplexityLean.TameRelations

/-! # Polynomial incidence relations and a dense family (Lemma 3.1, step 3) -/

noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates
open Tame

variable {X E : Type}

/-- Polynomial functions, presented syntactically to permit repeated variables. -/
inductive PolyExpr {X : Type} : (Vec X → ℝ) → Prop
  | const (c : ℝ) : PolyExpr fun _ => c
  | coord (i : X) : PolyExpr fun z => z i
  | add {a b} : PolyExpr a → PolyExpr b → PolyExpr fun z => a z + b z
  | sub {a b} : PolyExpr a → PolyExpr b → PolyExpr fun z => a z - b z
  | mul {a b} : PolyExpr a → PolyExpr b → PolyExpr fun z => a z * b z

theorem PolyExpr.sum (s : Finset E) {a : E → Vec X → ℝ} (h : ∀ i, PolyExpr (a i)) :
    PolyExpr fun z => ∑ i ∈ s, a i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (PolyExpr.const (X:=X) 0)
  | @insert i s hi ih => simpa [hi] using (h i).add ih

end MatrixComplexity.TransformerCacheUpdates
