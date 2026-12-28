import MatrixComplexityLean.SeedSelectGates

/-! # Removing inactive terms with a bounded remainder -/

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

variable {T : Type} [Fintype T] {L : Lens ℝ K}
    {E : Implicit K (XYZ p d q) X (Fin m) T} {u : XY p d q → K}
    {a : K} {z : T → K}
local notation "β₀" => base (jacobian u)
local notation "Z₀" => zz (XY p d q) K (Zed p q)

theorem partial_bounded (A : Finset I) (f : I → K)
    (h : ∀ i ∈ A, L.Limited (f i)) : L.Limited (∑ i ∈ A, f i) := by
  rw [← Finset.sum_attach A]
  exact limited_sum _ fun i => h _ i.property

theorem rows_bounded {P} (h : Approaches L (arguments E β₀ Finset.univ) P)
    (i : XY p d q) (k : Fin m) :
    L.Limited (E.L (E.U (β₀ (basisV K i))) k) ∧
      L.Limited (E.B (E.U (β₀ (basisV K i))) k) := by
  have he := h (x:=basisV K i) (a:=basisV ℝ i) (fun j => by
    rw [← up_basis L i]
    exact L.near_lift _)
  exact ⟨(he (.inl ⟨k,Finset.mem_univ _⟩)).limited,(he (.inr ⟨k,Finset.mem_univ _⟩)).limited⟩

theorem bounded_second {P} (h : Approaches L (arguments E β₀ Finset.univ) P)
    (he : ∀ k, ∃ a ≠ 0, L.Near (E.coeff k) a) (i j : XY p d q) (k : Fin m) :
    L.Limited (E.secondLift (β₀ (basisV K i)) (β₀ (basisV K j)) k) := by
  obtain ⟨_,_,hk⟩ := he k
  obtain ⟨hi,hi'⟩ := rows_bounded h i k
  obtain ⟨hj,hj'⟩ := rows_bounded h j k
  exact hk.limited.mul ((hi.mul hj').add (hi'.mul hj))

theorem Scaled.gates {P} (s : Scaled L E u a) (h : Approaches L (arguments E β₀ Finset.univ) P)
    (he : ∀ k, ∃ a ≠ 0, L.Near (E.coeff k) a)
    (y : T → ℝ) (i j : XY p d q) :
    let c := a • up L y
    L.Limited (quad E u c (active L E c) (basisV K i) j -
      dp (prod2 (basisV K i) (basisV K j)) (readG E c)) := by
  let c := a • up L y
  let A := active L E c
  let f := fun k => E.secondLift (β₀ (basisV K i)) (β₀ (basisV K j)) k * multipliers E c k
  have hh : L.Limited (∑ k ∈ Finset.univ \ A, f k) := by
    apply partial_bounded
    intro k hk
    exact (bounded_second h he i j k).mul (inactive_bound L E c (Finset.mem_sdiff.mp hk).2)
  have hx := s.cost y i j
  dsimp only
  rw [← basis_dp (quad E u c A (basisV K i)) j,gate_sum]
  change L.Limited ((∑ k, f k) - _) at hx
  rw [← Finset.sum_sdiff A.subset_univ] at hx
  have hr := hx.add hh.neg
  rwa [show ∀ x y z : K, x+y-z + -x=y-z from fun _ _ _ => by abel] at hr

end Singular

end MatrixComplexity.LimitedRandomness
