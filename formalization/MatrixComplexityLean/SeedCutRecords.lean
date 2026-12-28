import MatrixComplexityLean.SeedUnary
import MatrixComplexityLean.SeedChart

/-! # Eliminating inactive register variables from the observed forms -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

namespace Singular

open Geometry

open Straight
variable {T : Type} [Fintype T] (S : Straight ℝ I T m)
local notation "ι" => RingHom.id ℝ

variable (A : Finset (Fin m))

def tagged : MapV ℝ (Reg I m) (Records m T) :=
  merge (merge (LinearMap.pi fun i => if i ∈ A then (S.gate i).left.lin ι else 0)
    (LinearMap.pi fun i => if i ∈ A then (S.gate i).right.lin ι else 0)) (S.R ι)

def quiet (z : Reg I m → ℝ) :=
  S.R ι z=0 ∧ ∀ i ∈ A, (S.gate i).left.lin ι z=0 ∧ (S.gate i).right.lin ι z=0

theorem tag_zero (z) : tagged S A z=0 ↔ quiet S A z := by
  constructor
  · intro hz
    refine ⟨funext fun j => congrFun hz (.inr j), fun i hi => ⟨?_,?_⟩⟩
    · have h : (if i ∈ A then (S.gate i).left.lin ι else 0) z=0 := congrFun hz (.inl (.inl i))
      rwa [if_pos hi] at h
    have h : (if i ∈ A then (S.gate i).right.lin ι else 0) z=0 := congrFun hz (.inl (.inr i))
    rwa [if_pos hi] at h
  rintro ⟨h,hs⟩
  funext j
  rcases j with (i|i)|i
  · change (if i ∈ A then (S.gate i).left.lin ι else 0) z=0
    split
    · exact (hs _ ‹_›).1
    · rfl
  · change (if i ∈ A then (S.gate i).right.lin ι else 0) z=0
    split
    · exact (hs _ ‹_›).2
    · rfl
  exact congrFun h i

def loose (I : Type) : MapV ℝ (Fin m) (Reg I m) :=
  merge 0 (LinearMap.pi fun i => if i ∈ A then 0 else LinearMap.proj i)

def inactive := (tagged S A).comp (loose A I)

def undo := Classical.choose (genInv (inactive S A))

def records : MapV ℝ I (Records m T) :=
  (LinearMap.id - (inactive S A).comp (undo S A)).comp ((tagged S A).comp (bare _ _ _))

theorem records_full : records S Finset.univ = S.record ι := by
  have hz : loose (Finset.univ : Finset (Fin m)) I = 0 := by
    apply LinearMap.ext; intro x; funext j
    cases j <;> simp [loose,merge]
  have he : tagged S Finset.univ = merge (S.operands ι) (S.R ι) := by
    simp [tagged,operands]
  simp [records,inactive,hz,he,record]

end Singular

end MatrixComplexity.LimitedRandomness
