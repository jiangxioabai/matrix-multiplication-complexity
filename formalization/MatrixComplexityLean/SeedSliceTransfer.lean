import MatrixComplexityLean.SeedSliceValley

/-! # Stationarity on a constant transverse frame -/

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

theorem differentiate (h : Fixed B) {v : XY p d q → K} {σ : ℝ →+* K} {o : Alphabet K}
    {y : J⊕Empty → K} {δ : Motion K} (hu : δ.vec v = 0) (hf : S.Fixed σ δ)
    (hc : Compatible o δ) (hv : S.valid σ o (point B σ v y)) :
    δ (cost B S σ o v y) = dp (force B S σ o v y) (δ.vec y) := by
  have he := Straight.along hv hf hc
  have hm : δ.vec (point B σ v y) = zz (XY p d q) _ _ (action B σ (δ.vec y)) := by
    rw [point,translated_diff,hu,map_zero,zero_add,action,move σ h]
    rfl
  rw [force_pair,cost,half_diff,he.errors,hm,S.force_eq _ _ hv,Implicit.grad_spec]

theorem Minimum.germ (h : Minimum B S u R) (y : J⊕Empty → K)
    (hy : ∀ᶠ t in puncture, down b.L t y ∈ disk (J⊕Empty) R) :
    S.valid b.L.lift b.ext.ops (point B b.L.lift (up b.L u) y) := by
  apply b.ext.valid
  have hr : ∀ᶠ t in puncture, down b.L t (point B b.L.lift (up b.L u) y) =
      point B ι u (down b.L t y) :=
    (eventually_all.mpr fun j => point_sim B b.ext.sim u (y:=fun t => down b.L t y)
      (z:=y) (fun _ => Eventually.of_forall fun _ => rfl) j).mono fun _ h => funext h
  filter_upwards [hy,hr] with t ht he
  rw [he]
  exact h.valid _ ht

theorem Minimum.transfer (h : Minimum B S u R) (hf : Fixed B) (hC : S.vars ⊆ C) :
    Transfer b h.valley (cost B S b.L.lift b.ext.ops (up b.L u))
      (force B S b.L.lift b.ext.ops (up b.L u)) where
  cost y := cost_sim B S b.ext.sim u (y:=fun t => down b.L t y)
    (z:=y) (fun _ => Eventually.of_forall fun _ => rfl)
  force y := (eventually_all.mpr fun j => force_sim B S b.ext.sim u (y:=fun t => down b.L t y)
    (z:=y) (fun _ => Eventually.of_forall fun _ => rfl) j).mono fun _ h => funext h
  time y hy := differentiate hf (funext fun _ => b.fixed _) (fun _ _ => b.fixed _)
    b.compatible.1 (h.germ b y hy)
  base y hy j := differentiate hf (b.wu j) (fun a ha => (b.constants _ (hC ha)).2 j)
    (b.compatible.2.2 j) (h.germ b y hy)

end Slice

end MatrixComplexity.LimitedRandomness
