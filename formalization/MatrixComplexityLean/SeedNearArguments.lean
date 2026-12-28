import MatrixComplexityLean.SeedNearGate

/-! # Active argument matrices on the perturbed and unperturbed graphs -/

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

variable {L : Lens ℝ K}
open Straight
variable {T : Type} [Fintype T] (S : Straight ℝ I T m)
local notation "ι" => RingHom.id ℝ
variable {o : Extension realOps L} {x : I → ℝ} {z : I → K}

theorem near_arguments (o : Extension realOps L) (h : S.valid ι realOps x)
    (hz : ∀ i, L.Near (z i) (x i)) (hv : S.valid L.lift o.ops z)
    {B : MapV K J I} {P : MapV ℝ J I} (hp : Approaches L B P)
    (A : Finset (Fin m)) :
    Approaches L (arguments (S.system L.lift o.ops z hv) B A)
      (arguments (S.system ι realOps x h) P A) := by
  intro v a ha i
  have hh := regular_rows S o h hz (hp ha)
  simp_rw [S.forward_eq _ _ hv,S.forward_eq _ _ h] at hh
  cases i with
  | inl i => exact (hh i).1
  | inr i => exact (hh i).2

theorem near_tangent (L : Lens ℝ K) (u : XY p d q → ℝ) :
    Approaches L (base (jacobian (up L u))) (base (jacobian u)) := by
  intro x y h i
  cases i with
  | inl i => exact h i
  | inr i =>
    change L.Near (prod2 (up L u) x i) (prod2 u y i)
    unfold prod2
    apply near_sum
    intro k _
    exact ((L.near_lift _).mul (h _)).add ((h _).mul (L.near_lift _))

theorem near_point (u : XY p d q → ℝ) {e : Zed p q → K} (he : Tiny L e)
    (i : XYZ p d q) : L.Near (translate (up L u) e i) (graphPoint u i) := by
  cases i with
  | inl i => exact L.near_lift _
  | inr i =>
    change L.Near (prodVal (up L u) i + e i) (prodVal u i)
    rw [← up_prodVal]
    simpa [up] using (L.near_lift (prodVal u i)).add (he i)

end Singular

end MatrixComplexity.LimitedRandomness
