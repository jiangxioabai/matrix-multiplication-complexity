import MatrixComplexityLean.SeedVariation

/-! # Extracting a mixed measurement on complementary supports -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

variable [RCLike F] {L : Lens F K} {Z : Type} [Fintype Z]

variable {E : Energy K (I⊕Z)} {P : MapV K I Z} {M : (I → K) → (I → K) → Z → K}
  {a b z : I → K}


theorem lifted_pair (P : MapV K I Z) (E : Energy K (I⊕Z)) (x : Z → K) (z : I → K) :
    E.form (zz I K Z x) (base P z) = dp (adj (cross E P) z) x := by
  rw [cross_pair,adj_spec,dp_comm]

/-- Only a bounded image is needed for the mixed direction. No
comparison between different nonzero singular values occurs. -/
theorem LiftAlong.mixed (ha : LiftAlong L E P M a) (hb : LiftAlong L E P M b)
    (hm : Moving L E P M) (h1 : TameVec L a) (h2 : TameVec L z)
    (hy : TameVec L (adj (cross E P) z)) (h3 : M a z = 0) (h4 : M b z = 0)
    (h5 : M a (hb.δ.vec z) = 0) (h6 : M (hb.δ.vec a) z = 0) :
    L.Small (E.T hb.dir ha.dir (base P z) + dp (adj (cross E P) z) (M b a)) := by
  have h := hb.reg.small _ (ha.first hm h2 h3)
  rw [hb.varies.hess,hb.shift,h4,map_zero,add_zero] at h
  have h' := cancel_right h (ha.first hm (h2.derive hb.reg) h5)
  obtain ⟨hc⟩ := hm.lift _ (h1.derive hb.reg)
  have hv := hc.first hm h2 h6
  let r := hb.δ.vec ha.err - hc.err
  have hr : Tiny L r := (ha.tiny.derive hb.reg).sub hc.tiny
  have he : hb.δ.vec ha.dir = hc.dir + zz I K Z (M b a) + zz I K Z r := by
    unfold dir r
    rw [Motion.vec_add,hb.shift,zz_vec,map_sub]
    abel
  have hs := hr.dot' hy
  change L.Small (E.T hb.dir ha.dir (base P z) + E.form (hb.δ.vec ha.dir) (base P z)) at h'
  rw [he,E.swap _ (base P z),E.plus,E.plus,E.swap _ hc.dir,E.swap _ (zz _ _ _ _),
    E.swap _ (zz _ _ _ _),lifted_pair,lifted_pair] at h'
  have ht := small_sub (small_sub h' hv) hs
  convert ht using 1
  abel

theorem LiftAlong.mixed_near (ha : LiftAlong L E P M a) (hb : LiftAlong L E P M b)
    (hm : Moving L E P M) (h1 : TameVec L a) (h2 : TameVec L z)
    {u v : Z → F} (hy : ∀ i, L.Near (adj (cross E P) z i) (u i))
    (hv : ∀ i, L.Near (M b a i) (v i)) (h3 : M a z = 0) (h4 : M b z = 0)
    (h5 : M a (hb.δ.vec z) = 0) (h6 : M (hb.δ.vec a) z = 0) :
    L.Near (-E.T hb.dir ha.dir (base P z)) (dp u v) :=
  cancel_limit (ha.mixed hb hm h1 h2 (fun i => (hy i).limited) h3 h4 h5 h6) (near_dp hy hv)

end MatrixComplexity.LimitedRandomness
