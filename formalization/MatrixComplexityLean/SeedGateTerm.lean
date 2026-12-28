import MatrixComplexityLean.SeedFinitePrice

/-! # The dual value of a multiplication or division -/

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

def priceF (i : Fin m) : Module.Dual ℝ (ℜ → ℝ) := (LinearMap.proj i).comp (fee S)

def topPrice (i : Fin m) : Module.Dual ℝ (ℜ → ℝ) :=
  if (S.gate i).op = .mul then op₁ i else priceF S i
def lowPrice (i : Fin m) : Module.Dual ℝ (ℜ → ℝ) :=
  if (S.gate i).op = .mul then priceF S i else op₁ i

theorem low_nonzero {v : ℜ → ℝ} (h : openPrice S v) (i : Fin m) : lowPrice S i v ≠ 0 := by
  rcases h.binary i with e|e
  · rw [lowPrice,if_pos e]
    exact h.den i
  rw [lowPrice,if_neg (by simp [e])]
  obtain ⟨r,hr⟩ := (show ∃ r, priced S r v by simpa using (h 0).self_of_nhds)
  exact mult_nonzero hr i e (h.den i)

def balanceAt (w : ℜ → ℝ) (i : Fin m) :=
  gateC S u i * fee S w i - (gateA S u i * op₁ i w + gateB S u i * op₂ i w)

theorem gate_term (w : ℜ → ℝ) (i : Fin m)
    (g : (S.gate i).op = .mul ∨ (S.gate i).op = .div) (h : priced S u w)
    (hn : fee S w i ≠ 0) :
    balanceAt S u w i = linFrac (-(topPrice S i)) (op₂ i) (lowPrice S i) w := by
  have h₁ := h.2 i 1 0
  have h₂ := h.2 i 0 1
  have hc := gate_eq S u i
  have h0 : priceF S i w=fee S w i := rfl
  simp only [one_mul,zero_mul,zero_add,add_zero] at h₁ h₂
  rcases g with e|e
  · simp only [e,rate,one_mul,zero_mul,mul_zero,mul_one,zero_add,add_zero] at h₁ h₂
    rw [e,Op.act] at hc
    simp only [balanceAt,linFrac,topPrice,lowPrice,e,if_true,LinearMap.neg_apply,h0,h₁,h₂,hc]
    field_simp
    ring
  have hb := gate_regular S u w h i e
  simp only [e,rate,zero_mul,mul_zero,mul_one,sub_zero,zero_sub] at h₁ h₂
  rw [e,Op.act] at hc
  simp only [balanceAt,linFrac,topPrice,lowPrice,e,reduceCtorEq,if_false,
    LinearMap.neg_apply,h0,h₁,h₂,hc]
  field_simp
  ring

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
