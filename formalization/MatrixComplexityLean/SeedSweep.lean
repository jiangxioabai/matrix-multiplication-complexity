import MatrixComplexityLean.SeedDualCount

/-! # Admissible errors obtained by varying one factor on the graph -/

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

open Straight
variable {T : Type} [Fintype T] (S : Straight ℝ (XYZ p d q) T m)
    (u : XY p d q → ℝ)
local notation "ι" => RingHom.id ℝ


theorem read_errors (P : MapV ℝ X I) {L : MapV ℝ (XYZ p d q) I} {e : Zed p q → ℝ}
    (he : e ∈ perp ((LinearMap.ker (adj P)).map (adj (window L)))) :
    window L e ∈ LinearMap.range P := by
  rw [orth_ker]
  intro v hv
  rw [adj_spec]
  exact he _ ⟨v,hv,rfl⟩

theorem sweep_space (T₀ : MapV ℝ X (XY p d q)) (ht : ∀ x, prodVal (T₀ x) = 0)
    (h : ∀ᶠ v in 𝓝 u, holds S v) :
    invisible S u ((LinearMap.ker (adj ((slope (S.record ι) u).comp T₀))).map
      (adj (window (S.record ι)))) := by
  let L := S.record ι
  let P := (slope L u).comp T₀
  obtain ⟨B,hB⟩ := genInv P
  have htend : Tendsto (fun e => u+T₀ (B (window L e))) (𝓝 0) (𝓝 u) := by
    let G := T₀.comp (B.comp (window L))
    simpa using! (show Continuous (fun e => u+G e) from
      continuous_const.add G.continuous_of_finiteDimensional).tendsto 0
  filter_upwards [htend.eventually h] with e hv he
  let x := B (window L e)
  have heq : P x = window L e := by
    obtain ⟨z,hz⟩ := read_errors P (L:=L) he
    unfold x
    rw [← hz,hB]
  have hl : L (translate u e) = L (graphPoint (u+T₀ x)) := by
    have h0 : prod2 (T₀ x) (T₀ x) = 0 := by
      funext j
      change prod2 (T₀ x) (T₀ x) j = 0
      rw [prod2,Finset.sum_add_distrib]
      change prodVal (T₀ x) j + prodVal (T₀ x) j = 0
      simp [ht]
    rw [diff_out,midpoint,variation,h0,map_zero,smul_zero,add_zero]
    exact congrArg (L (graphPoint u) + ·) heq.symm
  exact (S.factors ι realOps hl).trans hv.2

theorem sweep (T₀ : MapV ℝ X (XY p d q)) (ht : ∀ x, prodVal (T₀ x) = 0)
    (h : ∀ᶠ v in 𝓝 u, holds S v) :
    ∃ W : SpaceV (Zed p q), invisible S u W ∧
      linearSize ((slope (S.record ι) u).comp T₀) + widthOf W ≤ linearSize (S.record ι) := by
  let L := S.record ι
  let P := (slope L u).comp T₀
  refine ⟨(LinearMap.ker (adj P)).map (adj (window L)),?_,?_⟩
  · exact sweep_space S u T₀ ht h
  · change linearSize P + _ ≤ linearSize L
    rw [← rank_adj P,rank_joint,← rank_adj L]
    apply size_ker
    intro v hv
    have hh {A : Type} [Fintype A] (G : MapV ℝ A (XYZ p d q)) : adj (L.comp G) v = 0 := by
      apply ext_dp
      intro z
      rw [dp_comm,← adj_spec,LinearMap.comp_apply,adj_spec,hv,dp_nil,nil_dp]
    exact Prod.ext (hh ((base (jacobian u)).comp T₀)) (hh (zz _ _ _))

end Geometry

end MatrixComplexity.LimitedRandomness
