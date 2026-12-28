import MatrixComplexityLean.SeedResponse
import MatrixComplexityLean.SeedLineTest

/-! # All gate denominators are nonzero at the base price -/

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

def openPrice (v : ℜ → ℝ) :=
  ∀ x, ∀ᶠ t in 𝓝 (0:ℝ), ∃ u, priced S u (v+t • x)

variable {S}

theorem openPrice.binary {v : ℜ → ℝ} (h : openPrice S v) (i : Fin m) :
    (S.gate i).op = .mul ∨ (S.gate i).op = .div := by
  by_contra! hn
  let x := basisV ℝ (Sum.inl (Sum.inr i) : ℜ)
  have hh : op₂ i x = 1 := by simp [op₂,x,basisV]
  suffices op₂ i x = 0 by exact one_ne_zero (hh.symm.trans this)
  apply (two_coeff (x:=op₂ i v) (y:=op₂ i x) ?_).2
  filter_upwards [(h x).filter_mono nhdsWithin_le_nhds] with t ht
  obtain ⟨u,hu⟩ := ht
  have hg := hu.2 i 0 1
  cases he : (S.gate i).op with
  | mul => exact (hn.1 he).elim
  | div => exact (hn.2 he).elim
  | exp | log => simpa [he,rate] using hg

theorem openPrice.den {v : ℜ → ℝ} (h : openPrice S v) (i : Fin m) : fee S v i ≠ 0 := by
  intro hv
  have hh (x : ℜ → ℝ) (hx : fee S x i=0) (a b : ℝ) :
      a*op₁ i x + b*op₂ i x=0 := by
    apply (two_coeff (x:=a*op₁ i v + b*op₂ i v) ?_).2
    filter_upwards [(h x).filter_mono nhdsWithin_le_nhds] with t ht
    obtain ⟨u,hu⟩ := ht
    have hg := hu.2 i a b
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hv,hx,
      mul_zero,zero_add] at hg
    linear_combination hg
  let x := basisV ℝ (Sum.inl (Sum.inl i) : ℜ)
  let y := basisV ℝ (Sum.inl (Sum.inr i) : ℜ)
  have hx : fee S x i ≠ 0 := by
    intro he
    simpa [x,op₁,basisV] using hh x he 1 0
  let z := fee S x i • y - fee S y i • x
  have hz : fee S z i = 0 := by simp [z,mul_comm]
  have hg : op₂ i z=0 := by simpa using hh z hz 0 1
  apply hx
  simpa [z,x,y,op₂,basisV] using hg

theorem mult_nonzero {v : ℜ → ℝ} {u : XY p d q → ℝ} (h : priced S u v) (i : Fin m)
    (he : (S.gate i).op = .div) (hn : fee S v i ≠ 0) : op₁ i v ≠ 0 := by
  have hg := h.2 i 1 0
  have hh : op₁ i v = (gateB S u i)⁻¹ * fee S v i := by simpa [he,rate] using hg
  rw [hh]
  exact mul_ne_zero (inv_ne_zero (gate_regular S u v h i he)) hn

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
