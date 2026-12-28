import MatrixComplexityLean.SeedSliceSolution
import MatrixComplexityLean.SeedSliceAxes

/-! # Recovery from a local slice, without a uniform radius -/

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

def Isolated (B : J → Zed p q → ℝ) (S : Straight ℝ (XYZ p d q) A m)
    (u : XY p d q → ℝ) := ∀ᶠ x in 𝓝 (0 : J → ℝ),
  S.res ι realOps (translate u (matrix B ι x)) = 0 → x = 0

theorem local_price (b : Coordinates realOps K (XY p d q) J C u w)
    (top : NoRetraction) (hd : 0 < d) (hj : 0 < size J)
    (hv : S.valid ι realOps (graphPoint u)) (he : S.res ι realOps (graphPoint u) = 0)
    (hC : S.vars ⊆ C) (hf : Fixed B) (hi : Isolated B S u) :
    phi p d q (size J) ≤ 4*(m:ℝ) := by
  have ht := (point_analytic B u 0).continuousAt.tendsto
  have h0 : point B ι u 0 = graphPoint u := by
    change translate u (matrix B ι 0) = _
    simp [translate,graphPoint]
  rw [h0] at ht
  obtain ⟨r,hr,hr',ha⟩ := small_disk (ht.eventually (hv.eventually real_smooth))
  obtain ⟨s,hs,hs',hb⟩ := small_disk hi
  have hh : Minimum B S u (min r s) :=
    ⟨fun _ h => ha _ (disk_down (min_le_left _ _) h),he,
      fun _ h => hb _ (disk_down (min_le_right _ _) h)⟩
  exact hh.price (b.expand (hr'.min hs')) hf (hC.trans (Finset.subset_insert _ _))
    top (lt_min hr hs) (by simp) hd hj

theorem of_subspace {W : Subspace (Zed p q)}
    (h : ∀ᶠ e in 𝓝 0, S.res ι realOps (translate u e) = 0 → e ∈ W)
    (hn : n ≤ codim W) :
    ∃ B : Fin n → Zed p q → ℝ, Fixed B ∧ Isolated B S u := by
  obtain ⟨B,hf,hB⟩ := transverse W hn
  refine ⟨B,hf,?_⟩
  have ht := (matrix B ι).continuous_of_finiteDimensional.tendsto 0
  rw [map_zero] at ht
  exact (ht.eventually h).mono fun y hy he => hB _ (hy he)

end Slice

end MatrixComplexity.LimitedRandomness
