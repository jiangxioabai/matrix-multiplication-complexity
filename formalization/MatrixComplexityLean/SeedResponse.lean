import MatrixComplexityLean.SeedPrices

/-! # Each gate contributes a two-coordinate price equation -/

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

namespace Double

open Straight
variable {T : Type} [Fintype T] (S : Straight ℝ (XYZ p d q) T m)
    (u : XY p d q → ℝ)
local notation "ι" => RingHom.id ℝ

local notation "ℜ" => Records m T
local notation "Λ" => S.record ι
local notation "J₀" => base (jacobian u)
local notation "φ" => S.forward ι realOps (graphPoint u)
local notation "y₀" => S.run ι realOps (graphPoint u)

def gateA (i : Fin m) := (S.gate i).left.app ι y₀
def gateB (i : Fin m) := (S.gate i).right.app ι y₀
def gateC (i : Fin m) := y₀ (.inr i)

def priced (w : ℜ → ℝ) := holds S u ∧ ∀ (i : Fin m) (x y : ℝ),
  x * op₁ i w + y * op₂ i w =
    rate (gateA S u i) (gateB S u i) (gateC S u i) x y (S.gate i).op * fee S w i

theorem actually_priced (h : ∀ᶠ x in 𝓝 u, holds S x) (hr : 2*m ≤ linearSize (pull Λ u))
    (w : ℜ → ℝ) (hw : pull Λ u w=0) : priced S u w := by
  refine ⟨h.self_of_nhds,fun i x y => ?_⟩
  let v := Sum.elim (x • basisV ℝ i) (y • basisV ℝ i)
  have hv : speeds S u v =
      rate (gateA S u i) (gateB S u i) (gateC S u i) x y (S.gate i).op • basisV ℝ i := by
    funext j
    by_cases e : j=i
    · subst j
      simp [speeds,v,basisV,gateA,gateB,gateC]
    · cases h : (S.gate j).op <;> simp [speeds,v,basisV,h,e,Ne.symm e,rate]
  have hh := prices S u h hr w hw v
  rw [hv,Link.pair v,dp_scale,basis_dp] at hh
  change dp (x • basisV ℝ i) _ + dp (y • basisV ℝ i) _ = _ at hh
  rw [dp_scale,dp_scale,basis_dp,basis_dp] at hh
  exact hh

theorem gate_eq (i : Fin m) :
    gateC S u i = Op.act realOps (gateA S u i) (gateB S u i) (S.gate i).op :=
  S.out ι realOps _ _

theorem gate_regular (w : ℜ → ℝ) (h : priced S u w)
    (i : Fin m) (hg : (S.gate i).op = .div) : gateB S u i ≠ 0 := by
  have he : Op.valid realOps (gateA S u i) (gateB S u i) (S.gate i).op := h.1.1 i
  rwa [hg,Op.valid] at he

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
