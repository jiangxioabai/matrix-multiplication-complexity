import MatrixComplexityLean.SeedAmplified

/-! # A bounded entrywise error is invisible to the limiting vertical rank -/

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

theorem bounded_diff {P T : MapV K I J}
    (h : ∀ i j, L.Limited ((P (basisV K i) j)-(T (basisV K i) j))) :
    L.count P ≤ linearSize T := by
  unfold linearSize
  rw [← L.shadow_rank (LinearMap.range T)]
  apply Submodule.finrank_mono
  rintro y ⟨x,hx,hy⟩
  refine ⟨T x,⟨x,rfl⟩,fun j => ?_⟩
  have hh : L.Small (P x j - T x j) := by
    have he : (P-T) x j = ∑ i, x i * (P (basisV K i) j - T (basisV K i) j) := by
      conv_lhs => rw [← ext_sum x,map_sum]
      simp [Finset.sum_apply]
    rw [show P x j-T x j = (P-T) x j from rfl,he]
    exact small_sum _ fun i => (hx i).times (h i j)
  simpa using (hy j).sub hh

def exchange (a : I → K) : MapV K (I⊕I) (I⊕I) where
  toFun x := Sum.elim (fun i => a i*x (.inr i)) (fun i => a i*x (.inl i))
  map_add' x y := by funext i; cases i <;> simp [mul_add]
  map_smul' c x := by funext i; cases i <;> simp <;> ring

theorem expensive {a : I → K} (h : ∀ i, ¬L.Limited (a i)) : Expands L (exchange a) := by
  intro x hx
  have he (i) {z : K} (hs : L.Limited (a i*z)) : L.Small z := by
    have hn : a i ≠ 0 := fun e => h i (e.symm ▸ L.small_zero.limited)
    have hi : L.Small (a i)⁻¹ := (L.limit (a i)).resolve_left (h i)
    simpa [inv_mul_cancel_left₀ hn] using hi.times hs
  rintro (i|i)
  · exact he i (hx (.inr i))
  · exact he i (hx (.inl i))

end Singular

end MatrixComplexity.LimitedRandomness
