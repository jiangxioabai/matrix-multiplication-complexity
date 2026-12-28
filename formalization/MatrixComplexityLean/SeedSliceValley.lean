import MatrixComplexityLean.SeedSliceSimulation

/-! # The isolated transverse minimum and its directional derivatives -/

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
variable (B : J → Zed p q → ℝ) (S : Straight ℝ (XYZ p d q) A m)

variable (u : XY p d q → ℝ) {R : ℝ}
theorem point_analytic (x : J⊕Empty → ℝ) : AnalyticAt ℝ (point B ι u) x := by
  apply analyticAt_pi_iff.mpr
  rintro (i|i)
  · exact analyticAt_const
  exact analyticAt_const.fun_add (analyticAt_pi_iff.mp (simple B x) i)

theorem point_line (x a : J⊕Empty → ℝ) :
    DVec (fun t : ℝ => point B ι u (x+t • a)) (zz (XY p d q) _ _ (action B ι a)) 0 := by
  intro i
  cases i with
  | inl i => exact hasDerivAt_const _ _
  | inr i =>
    simp only [point,shifted]
    exact (line (action B ι x) (action B ι a) i).const_add (prodVal u i)

theorem force_pair (σ : ℝ →+* K) (o : Alphabet K) (v : XY p d q → K)
    (x a : J⊕Empty → K) :
    dp (force B S σ o v x) a =
      dp (S.force σ o (point B σ v x)) (zz (XY p d q) _ _ (action B σ a)) := by
  rw [force,paired_empty,Link.pair (S.force _ _ _)]
  change _ = dp _ 0 + _
  rw [dp_nil,zero_add]; rfl

structure Minimum (R : ℝ) : Prop where
  valid : ∀ y ∈ disk (J⊕Empty) R, S.valid ι realOps (point B ι u y)
  vanishes : S.res ι realOps (graphPoint u) = 0
  isolated : ∀ x ∈ disk J R, S.res ι realOps (translate u (matrix B ι x)) = 0 → x = 0

variable {B S u}
def Minimum.valley (h : Minimum B S u R) : Valley J Empty R where
  cost := cost B S ι realOps u
  force := force B S ι realOps u
  analytic x hx := by
    have he (j : A) := ((h.valid x hx).res real_smooth j).fun_comp (point_analytic B u x)
    exact (Finset.analyticAt_fun_sum _ fun j _ => (he j).fun_mul (he j)).fun_div
      analyticAt_const two_ne_zero
  derivative x hx a := by
    have hd := Straight.valid.pot_curve (S:=S)
      (by simpa using h.valid x hx) real_smooth (point_line B u x a)
    simp only [zero_smul,add_zero] at hd
    rw [force_pair]
    exact hd
  flat y _ := by
    change halfSquare (S.res ι realOps (translate u (matrix B ι 0))) = _
    have ht : translate u 0 = graphPoint u := by simp [translate,graphPoint]
    rw [map_zero,ht,h.vanishes,halfSquare,nil_dp,zero_div]
  minimum _ _ := div_nonneg (Link.pos _) (by norm_num)
  unique x hx he := by
    apply h.isolated x hx
    apply Link.definite
    change dp (S.res ι realOps (translate u (matrix B ι x))) _ / 2 = 0 at he
    exact le_of_eq ((div_eq_zero_iff.mp he).resolve_right two_ne_zero)
  expr := cost_sim B S (Expr.sim _) u (y:=fun v : Sample ℝ (J⊕Empty) => v.2)
    (z:=0) fun j => Expr.var j
  expr_grad := force_sim B S (Expr.sim _) u (y:=fun v : Sample ℝ (J⊕Empty) => v.2)
    (z:=0) (fun j => Expr.var j)

end Slice

end MatrixComplexity.LimitedRandomness
