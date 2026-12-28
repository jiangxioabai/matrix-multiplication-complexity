import MatrixComplexityLean.SeedFibreSubspace
import MatrixComplexityLean.SeedFibreCodim

/-! # The local codimension hypothesis lies between the linear and transverse cases -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Deck
variable [RCLike F] {R : Rules F} [Fintype A] [Fintype I] [Fintype J]
  {c ε : ℝ} {u : XY p d q → F} {x : XYZ p d q → F}

variable {D : Deck A F p d q} {w : Law A}
open Dimension Slice
variable {R : Rules ℝ} {D : Deck A ℝ p d q} {u : XY p d q → ℝ} {s : Finset A}
local notation "ι" => RingHom.id ℝ

variable [Nonempty A]

theorem Valid.measured (h : Valid R D (uniform A) c ε) (hε : 0 ≤ ε)
    (ha : Affine R D) : Measured R D (threshold (size A) ε) := by
  filter_upwards [ha] with u hu
  intro s hs hc
  have hw := (cut hε s).mpr hc.ge
  choose V hv hh using fun i : s => hu i (hs i.property)
  refine ⟨V,hv,?_⟩
  filter_upwards [eventually_all.mpr hh] with z hz
  choose W hW using hz
  have ht : p*q ≤ ∑ i, codim (W i) := by
    suffices size (Zed p q) ≤ ∑ i, codim (W i) by simpa [size,Zed]
    apply linear_size
    filter_upwards [eventually_all.mpr hW] with e he h₀
    apply (correct_translate z e).mp
    by_contra hbad
    exact hw.not_ge (((uniform A).mono (fun i hi => (he ⟨i,hi⟩).2 (h₀ _))).trans
      (h.sound _ hbad))
  refine ⟨_,fun i => Module.finrank ℝ (W i),ht,fun i => ⟨?_,?_⟩⟩
  · apply le_of_eq
    simpa [Zed,codim] using (W i).finrank_quotient_add_finrank
  exact inside (W:=W i) ((hW i).mono fun _ h => h.1)

theorem Valid.measured_tail (h : Valid R D (uniform A) c ε)
    (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (dim : Frontier) (hr : R.ops=realOps) (hp : 0 < p) (hd : 0 < d) (hq : 0 < q)
    (hε : 0 ≤ ε) (ha : Measured R D (threshold (size A) ε)) :
    ∀ᵐ u : XY p d q → ℝ, c-ε ≤ (uniform A).mass
      (event D u (SliceCost p d q (threshold (size A) ε))) :=
  h.slice_tail hardy top hr hp hd hq hε (ha.sliced dim hr hp hq (threshold_pos _ _))

end Deck

end Machines

end MatrixComplexity.LimitedRandomness
