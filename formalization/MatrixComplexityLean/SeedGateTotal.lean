import MatrixComplexityLean.SeedGateTerm

/-! # Summing the prices on an accepting graph patch -/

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

def biasAll : ℜ → ℝ :=
  Sum.elim (Sum.elim (fun i => (S.gate i).left.bias)
    (fun i => (S.gate i).right.bias)) (fun i => (S.test i).bias)

theorem bias_eq (h : holds S u) :
    biasAll S + tags S y₀ = Sum.elim (Sum.elim (gateA S u) (gateB S u)) 0 := by
  funext j
  rcases j with (i|i)|i
  · rfl
  · rfl
  exact congrFun h.2 i

theorem balance_sum (h : holds S u) (w : ℜ → ℝ) :
    dp (biasAll S) w + ∑ i, balanceAt S u w i = -dp (Λ (graphPoint u)) w := by
  have hh := congrArg (fun x => dp x w) (bias_eq S u h)
  have he : dp (tags S y₀) w = dp (Λ (graphPoint u)) w + dp (gateC S u) (fee S w) :=
    decompose_tags S _ _ _
  simp only [dp_add,he] at hh
  rw [Link.pair (Sum.elim _ _),show Link.left (Sum.elim (Sum.elim (gateA S u) (gateB S u))
      (0:T → ℝ)) = Sum.elim (gateA S u) (gateB S u) from rfl,Link.pair (Sum.elim _ _)] at hh
  change dp (biasAll S) w + (dp (Λ (graphPoint u)) w + dp (gateC S u) (fee S w)) =
    dp (gateA S u) (fun i => op₁ i w) + dp (gateB S u) (fun i => op₂ i w) + dp 0 (Link.right w) at hh
  rw [nil_dp,add_zero] at hh
  simp only [balanceAt,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  unfold dp at hh ⊢
  linear_combination hh

def formula : Simple (ℜ → ℝ) (Fin m) where
  free := dotDual (Λ (graphPoint u) + biasAll S)
  f i := -(topPrice S i)
  g i := op₂ i
  h i := lowPrice S i

theorem formula_eq {v : ℜ → ℝ} (h : openPrice S v)
    (x : ℜ → ℝ) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ r, priced S r (v+t • x) →
      (formula S u).value (v+t • x) =
        dp (Λ (graphPoint u)) (v+t • x) - dp (Λ (graphPoint r)) (v+t • x) := by
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, fee S (v+t • x) i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact (show Continuous (fun t : ℝ => fee S v i + t * fee S x i) by fun_prop).continuousAt.eventually_ne
      (by simpa using h.den i)
  filter_upwards [hh] with t ht r hr
  let w := v+t • x
  change dp (Λ (graphPoint u) + biasAll S) w +
    ∑ i, linFrac (-(topPrice S i)) (op₂ i) (lowPrice S i) w = _
  rw [dp_add,add_assoc,← Finset.sum_congr (s₁:=Finset.univ) rfl
    (fun i _ => gate_term S r w i (h.binary i) hr (ht i)),balance_sum S r hr.1,sub_eq_add_neg]

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
