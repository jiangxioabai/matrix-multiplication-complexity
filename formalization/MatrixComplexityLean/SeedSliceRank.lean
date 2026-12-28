import MatrixComplexityLean.SeedSliceExtract

/-! # Border rank for the projected real multiplication tensor -/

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
variable {B : J → Zed p q → ℝ} {L : Lens ℝ K} {E : Energy K (XYZ p d q)}

namespace Jet
variable (r : Jet B L E)

theorem projected_limit (r : Jet B L E) (ht : Terms E.T m) :
    Projected (Fin d) (L.shadow (LinearMap.range (image E B L))) m := by
  let a := fun x : Mat ℝ (Fin p) (Fin d) =>
    pad (leftIn (Fin p) (Fin d) (Fin q)) (L.vec x)
  let b := fun y : Mat ℝ (Fin d) (Fin q) =>
    pad (rightIn (Fin p) (Fin d) (Fin q)) (L.vec y)
  let W := L.shadow (LinearMap.range (image E B L))
  have hp (v : W) : ∃ g, ∀ i, L.Near (image E B L g i) (v.val i) := by
    obtain ⟨u,⟨g,rfl⟩,hu⟩ := v.property
    exact ⟨g,hu⟩
  choose g hg using hp
  have hr := ht.minus.pull
    (fun x : (univ : Set (Mat ℝ (Fin p) (Fin d))) => r.lift (a x.val))
    (fun y : (univ : Set (Mat ℝ (Fin d) (Fin q))) => r.lift (b y.val))
    (fun v : W => plane B L (g v))
  apply push_border (L:=L) hr
  intro x y v
  rw [r.extract,triple_eq,dp_comm]
  apply near_dp _ (hg v)
  intro i
  have he : L.Small (r.extra (a x.val) (b y.val) i) :=
    r.error ((lens_vec L x.val).pad _) ((lens_vec L y.val).pad _) _
  have hn : L.Near (prod2 (a x.val) (b y.val) i) (mulM x.val y.val i) :=
    pair_near (fun _ => L.near_lift _) (fun _ => L.near_lift _) i
  simpa only [Pi.add_apply,add_zero] using hn.add he

theorem price (r : Jet B L E) (ht : Terms E.T m) (hd : 0 < d) (hj : 0 < size J) :
    phi p d q (size J) ≤ m := by
  have he : Module.finrank ℝ (L.shadow (LinearMap.range (image E B L))) = size J := by
    rw [shadow_rank,LinearMap.finrank_range_of_inj r.injective]
    simp [size]
  simpa using projected (r.projected_limit ht) (by simpa) hj he.ge
end Jet

end Slice

end MatrixComplexity.LimitedRandomness
