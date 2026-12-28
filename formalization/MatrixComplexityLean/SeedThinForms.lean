import MatrixComplexityLean.SeedThinRegroup
import MatrixComplexityLean.SeedThinSimpleCost

/-! # Assembling the four linear maps used by the second test -/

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
variable {ρ : Rules ℝ} {P : Bank ℝ I} {K : ℕ}
    (hc : Can.Constants P) (Z : (I → ℝ) → Triple p d) (hz : LineBank Z ⊆ P)
    (L : Layout p a u) (M : Layout d b v) {f : Fin a × Fin b → ℝ}
    {g : Fin b × Fin a → ℝ} {w : Zed a a → ℝ}

def portXY (L : Layout p a u) (M : Layout d b v) (Z : (I → ℝ) → Triple p d)
    (f : Fin a × Fin b → ℝ) (g : Fin b × Fin a → ℝ) : Bank ℝ I :=
  (range fun z : Fin u × Fin v => fun x => XL L M (Z x) f z.1 z.2) ∪
  (range fun z : Fin v × Fin u => fun x => YR L M (Z x) g z.1 z.2)

def portCB (L : Layout p a u) (Z : (I → ℝ) → Triple p d) (w : Zed a a → ℝ) : Bank ℝ I :=
  (range fun z : Zed u u => fun x => weightedC L (Z x) w z) ∪
  (range fun z : Fin a × Fin d × Fin u => fun x => weightedB L (Z x) w z.1 z.2.1 z.2.2)

def linearG (a d u v K : ℕ) := (u*v*K + v*u*K) + (u*u*K + a*(d*u)*K)
def linearW (a b d u v K l : ℕ) :=
  (u*v*formWork K (a*b) l + v*u*formWork K (b*a) l) +
  (u*u*formWork K (a*a) l + a*(d*u)*formWork K a l)

include hc hz
theorem forms_cost (hf : Simple K l f) (hg : Simple K l g) (hw : Simple K l w) :
    Can ρ P (linearG a d u v K) (linearW a b d u v K l)
      (portXY L M Z f g ∪ portCB L Z w) := by
  have hX := Can.array (R:=ρ)
    (fun z : Fin u × Fin v => fun x => XL L M (Z x) f z.1 z.2)
    (fun z => simple_cost hc hf
      (fun t x => lhs (Z x) (L (t.1,z.1)) (M (t.2,z.2))) (fun _ => hz ⟨.inl (.inl _),rfl⟩))
  have hY := Can.array (R:=ρ)
    (fun z : Fin v × Fin u => fun x => YR L M (Z x) g z.1 z.2)
    (fun z => simple_cost hc hg
      (fun t x => rhs (Z x) (M (t.1,z.1)) (L (t.2,z.2))) (fun _ => hz ⟨.inl (.inr _),rfl⟩))
  have hC := Can.array (R:=ρ)
    (fun z : Zed u u => fun x => weightedC L (Z x) w z)
    (fun z => simple_cost hc hw (fun t x => part L (claim (Z x)) t.1 t.2 z)
      (fun _ => hz ⟨.inr _,rfl⟩))
  have hB := Can.array (R:=ρ)
    (fun z : Fin a × Fin d × Fin u => fun x => weightedB L (Z x) w z.1 z.2.1 z.2.2)
    (fun z => simple_cost hc (hw.map (fun i => (z.1,i)))
      (fun i x => rhs (Z x) z.2.1 (L (i,z.2.2))) (fun _ => hz ⟨.inl (.inr _),rfl⟩))
  simpa [size,Zed,linearG,linearW] using! (hX.pair hY).pair (hC.pair hB)

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
