import MatrixComplexityLean.SeedRecorded

/-! # Saturation makes the actual operand differentials independent -/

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

theorem vanish_diff (h : ∀ᶠ x in 𝓝 u, holds S x) (x) :
    S.diff ι realOps (graphPoint u) (J₀ x) = 0 := by
  let f := fun t : ℝ => graphPoint (u+t • x)
  have hf : f 0 = graphPoint u := by simp [f]
  have ht : Tendsto (fun t : ℝ => u+t • x) (𝓝 0) (𝓝 u) := by
    simpa using (show Continuous (fun t : ℝ => u+t • x) by fun_prop).tendsto 0
  have he : S.valid ι realOps (f 0) := hf.symm ▸ h.self_of_nhds.1
  have hd := he.test_curve real_smooth (on_line u x)
  rw [← hf]
  funext j
  apply (hd j).unique
  exact (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
    ((ht.eventually h).mono fun _ ha => congrFun ha.2 j)

theorem bare_of (x : XYZ p d q → ℝ) (h : S.operands ι (φ x)=0) :
    φ x = bare _ _ _ x := by
  funext i
  rcases i with i|i
  · rfl
  have hl : (S.gate i).left.lin ι (φ x) = 0 := congrFun h (.inl i)
  have hr : (S.gate i).right.lin ι (φ x) = 0 := congrFun h (.inr i)
  rw [forward_out,update,hl,hr]
  change _ = 0
  cases (S.gate i).op <;> simp [rate]

theorem free_inputs (h : ∀ᶠ x in 𝓝 u, holds S x)
    (hr : 2*m ≤ linearSize (pull Λ u)) (v : Gates m → ℝ) :
    ∃ x, S.operands ι (φ (J₀ x)) = v := by
  let E := S.system ι realOps (graphPoint u) h.self_of_nhds.1
  let N := (S.operands ι).comp (E.U.comp J₀)
  have he (x) : N x = S.operands ι (φ (J₀ x)) := by
    rw [S.forward_eq _ _ h.self_of_nhds.1]; rfl
  have hf : 2*m ≤ linearSize N := by
    rw [pull,rank_adj] at hr
    refine hr.trans (size_ker ?_)
    intro x hx
    rw [he] at hx
    have hd := vanish_diff S u h x
    rw [diff] at hd
    have hb := bare_of S u _ hx
    rw [hb] at hx hd
    funext j
    rcases j with j|j
    · exact congrFun hx j
    · exact congrFun hd j
  have ht : LinearMap.range N = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (LinearMap.range N).finrank_le
    simpa [Gates,two_mul] using hf
  obtain ⟨x,hx⟩ := (show v ∈ LinearMap.range N by rw [ht]; trivial)
  exact ⟨x,(he x).symm.trans hx⟩

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
