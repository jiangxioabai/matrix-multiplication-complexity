import MatrixComplexityLean.SeedFixed

/-! # Passing the full recovered product to border rank -/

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

theorem FixedInput.full {L : Lens ℝ K} {E : Energy K (XYZ p d q)}
    (h : FixedInput L E) (ht : Terms E.T r) :
    Full ℝ (Fin p) (Fin d) (Fin q) r := by
  let a := fun x : Mat ℝ (Fin p) (Fin d) =>
    pad (leftIn (Fin p) (Fin d) (Fin q)) (L.vec x)
  let b := fun y : Mat ℝ (Fin d) (Fin q) =>
    pad (rightIn (Fin p) (Fin d) (Fin q)) (L.vec y)
  have hr := ht.minus.pull (fun x => h.lift (a x)) (fun y => h.lift (b y))
    (fun i => zz (XY p d q) K (Zed p q) (h.measure i))
  apply push_border (L:=L) hr
  intro x y i
  have he : L.Small (h.extra (a x) (b y) i) :=
    h.error ((lens_vec L x).pad _) ((lens_vec L y).pad _) _
  have hn : L.Near (prod2 (a x) (b y) i) (mulM x y i) :=
    pair_near (fun _ => L.near_lift _) (fun _ => L.near_lift _) i
  rw [h.extract]
  rw [Pi.add_apply]
  exact (show L.Near _ (mulM x y i) by simpa using hn.add he)

theorem cut_full (a b : ℝ) : cut a b (a+b) = a := by
  rw [cut,add_sub_cancel_right,max_eq_left (min_le_left _ _)]

theorem phi_full {x y z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    phi x y z (x*z) = rho x y z := by
  rw [phi,optimum,Real.log_mul hx.ne' hz.ne',cut_full,add_comm (Real.log x),cut_full,rho]

theorem Full.exact_lower [RCLike F] (h : Full F (Fin p) (Fin d) (Fin q) r)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) : rho p d q ≤ r := by
  let M := basisV (I:=Zed p q) F
  have he : ∀ z : Mat F (Fin p) (Fin q), coordMap M z = z := fun z =>
    funext fun i => dp_basis z i
  have hi := Nat.mul_pos hp hq
  have hh := projected_product M (fun z => ⟨z,he z⟩)
    (show 0 < Fintype.card (Fin d) by simpa)
    (show 0 < Fintype.card (Zed p q) by simpa [Zed] using hi)
    (r:=r) (by simp_rw [he]; exact h)
  simpa only [Zed,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    phi_full (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq)] using hh

end MatrixComplexity.LimitedRandomness
