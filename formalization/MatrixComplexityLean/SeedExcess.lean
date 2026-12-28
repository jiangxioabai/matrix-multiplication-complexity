import MatrixComplexityLean.SeedMinor

/-! # The dimension cost of an additional direction -/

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

namespace Geometry

variable {U : Set (XY p d q → ℝ)}
variable {W H : SpaceV (Zed p q)} {S T : Finset (Fin d)} {k : Fin d}
  {u v : XY p d q → ℝ} {L : MapV ℝ (XYZ p d q) I}
variable {V : Set (XY p d q → ℝ)}
variable {M : Zed p q → ℝ} {i : Fin p} {j : Fin q}
    {a : Fin p → ℝ} {b : Fin q → ℝ}


theorem enough (hm : M ∈ W) (h₀ : M (i,j) ≠ 0) : 2 ≤ width W := by
  by_contra! ht
  rw [narrow ht] at hm
  exact h₀ (congrFun (show M=0 from hm) (i,j))

theorem vanishL (ha : a ∈ perp (cols W)) : foot W d ≤ LinearMap.ker (atL a) := by
  rintro _ ⟨f,rfl⟩
  exact funext fun k => ha _ (f k).1.property

theorem vanishR (hb : b ∈ perp (rows W)) : foot W d ≤ LinearMap.ker (atR b) := by
  rintro _ ⟨f,rfl⟩
  exact funext fun k => hb _ (f k).2.property

theorem excess {E : SpaceV (XY p d q)} {P : MapV ℝ (XY p d q) (Fin d)}
    (hd : 0 < d) (hw : 2 ≤ width W) (hf : foot W d ≤ E)
    (hk : foot W d ≤ LinearMap.ker P)
    (hs : Function.Surjective (P.comp E.subtype)) :
    3*d ≤ widthOf E ∧
    (widthOf E ≤ 3*d → width W = 2 ∧ ∀ x ∈ E, P x = 0 → x ∈ foot W d) := by
  let G := P.comp E.subtype
  let H := (LinearMap.ker G).map E.subtype
  have h : foot W d ≤ H := fun x hx => ⟨⟨x,hf hx⟩,hk hx,rfl⟩
  have he : d + widthOf H = widthOf E := by
    have e := G.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_pi,Fintype.card_fin] at e
    unfold widthOf H
    rwa [← (Submodule.equivMapOfInjective E.subtype E.injective_subtype
      (LinearMap.ker G)).finrank_eq]
  have hu : d * width W ≤ widthOf H := by rw [← foot_size]; exact Submodule.finrank_mono h
  have ht := (Nat.mul_le_mul_left d hw).trans hu
  refine ⟨by omega,fun hb => ?_⟩
  have h0 : width W = 2 := by
    have : d*width W ≤ d*2 := by omega
    exact le_antisymm (Nat.le_of_mul_le_mul_left this hd) hw
  have hh : widthOf H ≤ widthOf (foot W d) := by rw [foot_size,h0]; omega
  refine ⟨h0,fun x hx hz => ?_⟩
  rw [Submodule.eq_of_le_of_finrank_le h hh]
  exact ⟨⟨x,hx⟩,hz,rfl⟩

end Geometry

end MatrixComplexity.LimitedRandomness
