import MatrixComplexityLean.SeedSliceTransfer
import MatrixComplexityLean.SeedSliceRank

/-! # Partial recovery from a single real accepting germ -/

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

namespace Slice
open Link
local notation "ι" => RingHom.id ℝ
variable {B : J → Zed p q → ℝ} {S : Straight ℝ (XYZ p d q) A m}
  {u : XY p d q → ℝ} {w : J → ℝ} {C : Finset ℝ}
  {R : ℝ} [CharZero K] (b : Coordinates realOps K (XY p d q) J C u w)

theorem Minimum.price (b : Coordinates realOps K (XY p d q) J C u w) (h : Minimum B S u R) (hf : Fixed B) (hC : S.vars ⊆ C)
    (top : NoRetraction) (hR : 0 < R) (hr : R ∈ C) (hd : 0 < d) (hj : 0 < size J) :
    phi p d q (size J) ≤ 4*(m:ℝ) := by
  obtain ⟨z,hz,hv,hg⟩ := stationary b top hR hr (h.transfer b hf hC)
  let x := point B b.L.lift (up b.L u) z
  have H : S.valid b.L.lift b.ext.ops x := h.germ b z hz
  let T := S.system _ _ _ H
  let E := T.energy (S.res b.L.lift b.ext.ops x) b.t
  have hrank : Terms E.T (4*m) := by
    simpa [E,size] using T.energy_terms (S.res b.L.lift b.ext.ops x) b.t
  have hm : ∀ δ : Motion K, δ b.t = 0 → Compatible b.ext.ops δ →
      (∀ a ∈ C, δ (b.L.lift a) = 0) → Varies E δ (δ.vec x) := fun δ hδ hc hh =>
    (Straight.along H (fun a ha => hh a (hC ha)) hc).varies b.nonzero hδ
  have hjt : Nonempty (Jet B b.L E) := by
    refine ⟨⟨up b.L u,action B b.L.lift z,up b.L w,b.U,b.W,hf,?_,fun i =>
      (b.upMotion i).regular,b.du,b.wu,b.dw,b.uw,?_,?_,?_⟩⟩
    · exact fun i => small_sum Finset.univ fun j => (hv (.inl j)).left (b.L.near_lift _).limited
    · funext j
      have he := congrFun hg (.inl j)
      have hu : ∑ i, (S.force b.L.lift b.ext.ops x (.inr i))*b.L.lift (B j i) =
          b.t * up b.L w j := he
      rw [S.force_eq _ _ H] at hu
      change (∑ i, (b.t⁻¹ * (T.grad (S.res b.L.lift b.ext.ops x) (.inr i))) *
        b.L.lift (B j i)) = _
      simp only [mul_assoc,← Finset.mul_sum]
      exact (congrArg (b.t⁻¹ * ·) hu).trans (inv_mul_cancel_left₀ b.nonzero _)
    · intro a
      apply hm _ _ (Compatible.combine b.compatible.2.1 a)
      · intro c hc
        rw [Motion.combine_apply]
        exact Finset.sum_eq_zero fun j _ => by rw [(b.constants c hc).1 j,mul_zero]
      · simp [Motion.combine_apply,b.frozen.1]
    · intro j
      exact hm _ (b.frozen.2 j) (b.compatible.2.2 j) (fun a ha => (b.constants a ha).2 j)
  exact_mod_cast hjt.some.price hrank hd hj

end Slice

end MatrixComplexity.LimitedRandomness
