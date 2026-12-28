import MatrixComplexityLean.SeedFreeInputs

/-! # Dual prices of frozen registers and the chain rule at a graph point -/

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

def tags : MapV ℝ (Reg (XYZ p d q) m) ℜ := merge (S.operands ι) (S.R ι)
def fee : MapV ℝ ℜ (Fin m) := adj ((tags S).comp (zz _ _ _))

def op₁ (i : Fin m) : Module.Dual ℝ (ℜ → ℝ) := LinearMap.proj (.inl (.inl i))
def op₂ (i : Fin m) : Module.Dual ℝ (ℜ → ℝ) := LinearMap.proj (.inl (.inr i))

theorem decompose_tags (a : XYZ p d q → ℝ) (z : Fin m → ℝ) (w : ℜ → ℝ) :
    dp (tags S (Sum.elim a z)) w = dp (Λ a) w + dp z (fee S w) := by
  have he : Sum.elim a z = bare _ _ _ a + zz _ _ _ z := by
    funext i
    cases i <;> simp [bare,zz,merge]
  rw [he,map_add,dp_add,fee,← adj_spec]; rfl

def speeds (x : Gates m → ℝ) (i : Fin m) :=
  rate ((S.gate i).left.app ι y₀) ((S.gate i).right.app ι y₀)
    (y₀ (.inr i)) (x (.inl i)) (x (.inr i)) (S.gate i).op

theorem prices (h : ∀ᶠ x in 𝓝 u, holds S x) (hr : 2*m ≤ linearSize (pull Λ u))
    (w : ℜ → ℝ) (hw : pull Λ u w=0) (x : Gates m → ℝ) :
    dp x (Link.left w) = dp (speeds S u x) (fee S w) := by
  obtain ⟨v,hv⟩ := free_inputs S u h hr x
  have he : tags S (φ (J₀ v)) = Sum.elim x 0 := by
    funext i
    cases i with
    | inl i => exact congrFun hv i
    | inr i => exact congrFun (vanish_diff S u h v) i
  have hz : φ (J₀ v) = Sum.elim (J₀ v) (speeds S u x) := by
    rw [← hv]
    funext i
    cases i with
    | inl i => rfl
    | inr i => rw [forward_out]; rfl
  have h1 := decompose_tags S (J₀ v) (speeds S u x) w
  have h2 : dp (Λ (J₀ v)) w=0 := by
    change dp (slope Λ u v) w=0
    rw [adj_spec,show adj (slope Λ u) w=0 from hw,dp_nil]
  rw [← hz,he,h2,zero_add,Link.pair] at h1
  change dp x (Link.left w) + dp 0 (Link.right w) = _ at h1
  rwa [nil_dp,add_zero] at h1

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
