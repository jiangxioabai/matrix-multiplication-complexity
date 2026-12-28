import MatrixComplexityLean.SeedProbeRead

/-! # The base motions leave the transverse arc fixed -/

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

open Straight
local notation "ι" => RingHom.id ℝ
variable {T : Type} [Fintype T] {S : Straight ℝ (XYZ p d q) T m}
    {u : XY p d q → ℝ} {L : Lens ℝ K} {a : K}
open Arcs
variable {e : ℝ → Zed p q → ℝ} {v : Zed p q → K}

variable [CharZero K] {C : Finset ℝ} {w : I → ℝ}
  (b : Coordinates realOps K (XY p d q) I C u w)

theorem drive (hs : S.vars ⊆ C) (h : ∀ᶠ x in 𝓝 u, holds S x)
    {y : A → Zed p q → ℝ} (hy : ∀ j l, y j l ∈ C)
    (hb : Built y e) (ht : ∀ j, BoundedBy k (fun t => probes S u j (e t))) :
    ∃ r : Point S u b.L, (∀ᶠ t in puncture, down b.L t r.z = translate u (e t)) ∧
      Nonempty (Scaled b.L r.sys (up b.L u) (b.t^k)⁻¹) := by
  have hτ : ∀ᶠ t in puncture, b.L.read t b.t=t := by simpa using b.time
  obtain ⟨v,hd,hv⟩ := hb.realize b.U
    (fun i j l => (b.constants _ (hy j l)).1 i) b.t b.frozen.1
  have he : ∀ᶠ t in puncture, down b.L t v=e t := by
    filter_upwards [hv,hτ] with t hv hτ using hv.trans (congrArg e hτ)
  have hn : Tiny b.L v := by
    have h0 := hb.analytic.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    rw [hb.origin] at h0
    exact tendsto_pi_nhds.mp (h0.congr' (he.mono fun _ he => he.symm))
  have hr := near_point u hn
  have hv' : S.valid b.L.lift b.ext.ops (translate (up b.L u) v) :=
    b.ext.valid S ((tendsto_pi_nhds.mpr hr).eventually (h.self_of_nhds.1.eventually real_smooth))
  let r : Point S u b.L := ⟨b.ext,_,hv',hr,h⟩
  have hread := read_error u he
  refine ⟨r,hread,⟨⟨S.res b.L.lift b.ext.ops r.z,b.U,fun i => (b.upMotion i).regular,
    b.du,?_,?_,?_⟩⟩⟩
  · intro i
    have hf : S.Fixed b.L.lift (b.U i) := fun c hc => (b.constants c (hs hc)).1 i
    have hh := Straight.along hv' hf (b.compatible.2.1 i)
    rw [translated_diff,b.du,hd,map_zero,add_zero] at hh
    exact hh
  · intro i
    simpa [one_div] using (b.U i).quot 1 (pow_ne_zero k b.nonzero)
      (frozen_pow _ (b.frozen.1 i) k)
  · intro j
    exact (scale_rule k hτ (r.read_res hread j)).mpr (ht j)

end Singular

end MatrixComplexity.LimitedRandomness
