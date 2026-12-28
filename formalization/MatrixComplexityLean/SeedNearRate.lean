import MatrixComplexityLean.SeedRead
import MatrixComplexityLean.SeedActiveRank
import MatrixComplexityLean.SeedAmplified

/-! # Control of operand derivatives on a regular perturbation -/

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
open Straight
variable {T : Type} [Fintype T] (S : Straight ℝ I T m)
local notation "ι" => RingHom.id ℝ
variable {o : Extension realOps L} {x : I → ℝ} {z : I → K}

theorem row_near (r : Row ℝ I) (h : ∀ i, r.wt i ≠ 0 → L.Near (z i) (x i)) :
    L.Near (r.lin L.lift z) (r.lin ι x) := by
  change L.Near (∑ i, L.lift (r.wt i) * z i) (∑ i, r.wt i*x i)
  apply near_sum
  intro i _
  by_cases he : r.wt i=0
  · simpa [he] using L.small_zero
  exact (L.near_lift _).mul (h i he)

theorem app_near (r : Row ℝ I) (h : ∀ i, L.Near (z i) (x i)) :
    L.Near (r.app L.lift z) (r.app ι x) :=
  (L.near_lift _).add (row_near r fun i _ => h i)

theorem quotient_near {x y : K} {a b : ℝ} (ha : L.Near x a)
    (hb : L.Near y b) (h : b ≠ 0) : L.Near (x/y) (a/b) := by
  simpa [div_eq_mul_inv] using ha.mul (hb.inv h)

theorem rate_near {a b c u v : ℝ} {a' b' c' u' v' : K} {g : Op}
    (h : g.valid realOps a b) (ha : L.Near a' a) (hb : L.Near b' b) (hc : L.Near c' c)
    (hu : L.Near u' u) (hv : L.Near v' v) : L.Near (rate a' b' c' u' v' g) (rate a b c u v g) := by
  cases g
  · exact (hu.mul hb).add (ha.mul hv)
  · exact quotient_near (hu.sub (hc.mul hv)) hb h
  · exact hc.mul hu
  · exact quotient_near hu ha h.2.2.2

theorem run_near (o : Extension realOps L) (h : S.valid ι realOps x)
    (hz : ∀ i, L.Near (z i) (x i)) (i) :
    L.Near (S.run L.lift o.ops z i) (S.run ι realOps x i) := by
  have ht : Tendsto (fun t => down L t z) puncture (𝓝 x) := tendsto_pi_nhds.mpr hz
  apply ((h.analytic real_smooth i).continuousAt.tendsto.comp ht).congr'
  exact (o.sim.run S (x:=fun t => down L t z) (k:=z)
    (fun _ => Eventually.of_forall fun _ => rfl) i).mono fun _ e => e.symm

theorem forward_near (o : Extension realOps L) (h : S.valid ι realOps x)
    (hz : ∀ i, L.Near (z i) (x i)) {v : I → K} {a : I → ℝ}
    (hv : ∀ i, L.Near (v i) (a i)) (i) :
    L.Near (S.forward L.lift o.ops z v i) (S.forward ι realOps x a i) := by
  induction i using S.byRow with
  | hi i => exact hv i
  | hg i hl hr =>
    rw [S.forward_out,S.forward_out]
    have hy := run_near S o h hz
    exact rate_near (h i) (app_near _ hy) (app_near _ hy) (hy _) (row_near _ hl) (row_near _ hr)

end Singular

end MatrixComplexity.LimitedRandomness
