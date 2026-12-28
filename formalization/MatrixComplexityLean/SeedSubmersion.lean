import MatrixComplexityLean.SeedSolve

/-! # Variations of the generic target span the output measurement space -/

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

namespace Holomorphic

variable {o : Alphabet ℂ}
variable {T : Type} [Fintype T] (S : Straight ℂ (XYZ p d q) T m)
    (B : MapV ℂ I (Zed p q)) (P : MapV ℂ T I)
    (u : XY p d q → ℂ)
local notation "ι" => RingHom.id ℂ

variable [CharZero K] {C : Finset ℂ} {u : XY p d q → ℂ} {w : I → ℂ}
  (b : Coordinates o K (XY p d q) I C u w)


theorem moving_scale {a : K} {δ : Motion K} (ha : δ a = 0) (z : I → K) :
    δ.vec (a • z) = a • δ.vec z := by
  ext i
  simp [Motion.mul,ha]

theorem onto_of_basis (M : MapV K J I) {a : K} (ha : a ≠ 0) (z : I → J → K)
    (hz : ∀ i, M (z i) = a • basisV K i) : Function.Surjective M := by
  intro x
  refine ⟨∑ i, x i • a⁻¹ • z i,?_⟩
  simp only [map_sum,map_smul,hz,inv_smul_smul₀ ha]
  exact ext_sum x

theorem submersion (hs : S.vars ⊆ C) (hp : entries P ⊆ C)
    (e : Zed p q → K) (hv : S.valid b.L.lift b.ext.ops (translate (up b.L u) e))
    (he : extendMap b.L P (S.res b.L.lift b.ext.ops (translate (up b.L u) e)) =
        b.t • up b.L w) :
    Function.Surjective (((extendMap b.L P).comp (S.system _ _ _ hv).testGradient).comp
      (zz (XY p d q) K (Zed p q))) := by
  apply onto_of_basis _ b.nonzero (fun i => (b.W i).vec e)
  intro i
  have hc (a : ℂ) (ha : a ∈ C) := (b.constants a ha).2 i
  have hf : S.Fixed b.L.lift (b.W i) := fun a ha => hc a (hs ha)
  have ht := Straight.along hv hf (b.compatible.2.2 i)
  have h := congrArg (b.W i).vec he
  rw [extend_fixed P (fun a ha => hc a (hp ha)),ht.errors,
    translated_diff,b.wu,map_zero,zero_add,moving_scale (b.frozen.2 i),b.dw] at h
  exact h

end Holomorphic

end MatrixComplexity.LimitedRandomness
