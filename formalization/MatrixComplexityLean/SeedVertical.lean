import MatrixComplexityLean.SeedVariation

/-! # The output-Hessian identity with a moving restricted input -/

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

variable {g : Z → K}

/-- A moving lift with bounded mixed image can be differentiated
before multiplying by the output test. The derivative of the lift is
paired only with a quantity tending to zero. -/
theorem LiftAlong.vertical_test (hb : LiftAlong L E P M b) (ha : TameVec L a)
    (hc : TameVec L (adj (cross E P) a)) (hg : Tiny L g) (ht : Tiny L (cross E P g)) :
    L.Small (E.T hb.dir (zz I K Z g) (base P a) + dp (vertical E g) (M b a)) := by
  have hz (x : Z → K) (hx : Tiny L x) : L.Small (E.form (zz I K Z x) (base P a)) := by
    rw [cross_pair,adj_spec]
    exact hx.dot hc
  have he := hb.reg.small _ (hz g hg)
  rw [hb.varies.hess,zz_vec,hb.shift,E.plus,cross_pair _ _ g (hb.δ.vec a),vert_pair] at he
  have hs := small_sub (small_sub he (hz _ (hg.derive hb.reg))) (ht.dot (ha.derive hb.reg))
  convert hs using 1
  unfold dir
  abel

theorem LiftAlong.vertical_near (hb : LiftAlong L E P M b) (ha : TameVec L a)
    (hc : TameVec L (adj (cross E P) a)) (hg : Tiny L g) (ht : Tiny L (cross E P g))
    {u v : Z → F} (hu : ∀ i, L.Near (vertical E g i) (u i))
    (hv : ∀ i, L.Near (M b a i) (v i)) :
    L.Near (-E.T hb.dir (zz I K Z g) (base P a)) (dp u v) :=
  cancel_limit (hb.vertical_test ha hc hg ht) (near_dp hu hv)

end MatrixComplexity.LimitedRandomness
