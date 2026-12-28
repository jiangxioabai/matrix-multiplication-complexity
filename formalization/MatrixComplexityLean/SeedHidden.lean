import MatrixComplexityLean.SeedRecorded
import MatrixComplexityLean.SeedJointRecovery

/-! # Common undetected errors and a lower bound on the sum of dimensions -/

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

def perp (W : SpaceV I) := {e | ∀ w ∈ W, dp e w = 0}

theorem perp_scale {W : SpaceV I} {e : I → ℝ} (h : e ∈ perp W) (t : ℝ) : t • e ∈ perp W :=
  fun w hw => by rw [dp_scale,h w hw,mul_zero]

theorem perp_size (W : A → SpaceV I)
    (h : ∀ᶠ e in 𝓝 (0 : I → ℝ), (∀ i, e ∈ perp (W i)) → e = 0) :
    size I ≤ ∑ i, widthOf (W i) := by
  let t : (I → ℝ) →ₗ[ℝ] ((i : A) → Module.Dual ℝ (W i)) :=
    LinearMap.pi fun i => (W i).subtype.dualMap.comp (dualMap ℝ I)
  have hi : Function.Injective t := by
    rw [injective_iff_map_eq_zero]
    intro e he
    have hp (i : A) : e ∈ perp (W i) :=
      fun w hw => LinearMap.congr_fun (congrFun he i) ⟨w,hw⟩
    obtain ⟨r,hr,hh,_⟩ := small_step h e
    rw [zero_add] at hh
    exact (smul_eq_zero.mp (hh (fun i => perp_scale (hp i) r))).resolve_left hr
  have ht := LinearMap.finrank_le_finrank_of_injective hi
  simpa [Module.finrank_pi_fintype,Module.finrank_linearMap,Module.Dual,widthOf,size] using ht

open Straight
variable {T : Type} [Fintype T] (S : Straight ℝ (XYZ p d q) T m)
    (u : XY p d q → ℝ)
local notation "ι" => RingHom.id ℝ

def invisible (W : SpaceV (Zed p q)) :=
  ∀ᶠ e in 𝓝 (0 : Zed p q → ℝ), e ∈ perp W → S.res ι realOps (translate u e) = 0

variable {U V : Set (XY p d q → ℝ)}
theorem hidden (top : Link.NoRetraction) (c : Nested (S.record ι) U V) (hu : u ∈ V)
    (h : ∀ᶠ x in 𝓝 u, holds S x) : invisible S u (total (S.record ι) V) := by
  let L := S.record ι
  have he : ∀ᶠ v in 𝓝 u, ∀ e ∈ perp (total L V), ∀ w ∈ normals L v, dp e w = 0 := by
    filter_upwards [c.inner.mem_nhds hu] with v hv e he w hw
    exact he w (normal_total hv hw)
  filter_upwards [transport L u top (c.flat _ (c.inside hu)) he h] with e he h₀
  obtain ⟨v,hv,hL⟩ := he h₀
  exact (S.factors ι realOps hL).trans hv.2

theorem size_hidden {M N : A → ℕ} (R : Family A p d q M N) (h : Family.Patch R u)
    (W : A → SpaceV (Zed p q)) (he : ∀ i, invisible (R i) u (W i)) :
    p*q ≤ ∑ i, widthOf (W i) := by
  have hh : ∀ᶠ e in 𝓝 (0 : Zed p q → ℝ), (∀ i, e ∈ perp (W i)) → e = 0 := by
    filter_upwards [h.isolates,eventually_all.mpr he] with e hs hr h0
    exact hs (fun i => hr i (h0 i))
  simpa [size,Zed] using perp_size W hh

end Geometry

end MatrixComplexity.LimitedRandomness
