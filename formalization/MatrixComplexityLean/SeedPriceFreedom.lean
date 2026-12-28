import MatrixComplexityLean.SeedPriceSubmersion

/-! # Small parts of a transcript cannot exclude local perturbations -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Accounting
open Deck Geometry
variable [Fintype I] [Fintype J]
variable {L : MapV ℝ (XYZ p d q) I} {u : XY p d q → ℝ}

def free (u : XY p d q → ℝ) :=
  ∀ s : Finset (XYZ p d q), s.card ≤ 2*d →
    ∀ U : Set (XYZ p d q → ℝ), (∀ᶠ v in 𝓝 u, graphPoint v ∈ U) →
      ∀ᶠ y in 𝓝 (graphPoint u), ∃ z ∈ U, ∀ i ∈ s, z i=y i

def restrict (s : Finset I) : MapV ℝ I s := LinearMap.pi fun i => LinearMap.proj i.val

theorem unrestricted (s : Finset I) : Function.Surjective (restrict s) := by
  intro y
  refine ⟨fun i => if h : i ∈ s then y ⟨i,h⟩ else 0,?_⟩
  ext i
  simp [restrict,i.2]

theorem free_ae (top : Link.NoRetraction) :
    ∀ᵐ u : XY p d q → ℝ, free u := by
  apply ae_all_iff.mpr
  intro s
  by_cases hs : s.card ≤ 2*d
  · have hr : size s ≤ 2*d := by simpa [size] using hs
    filter_upwards [regular (L:=restrict s) (unrestricted _) hr] with u hu _ U h
    filter_upwards [onto_near top hu (U:={v|graphPoint v ∈ U}) h] with y hy
    obtain ⟨v,hv,he⟩ := hy
    exact ⟨graphPoint v,hv,fun i hi => congrFun he.symm ⟨i,hi⟩⟩
  exact Eventually.of_forall fun _ h => (hs h).elim

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
