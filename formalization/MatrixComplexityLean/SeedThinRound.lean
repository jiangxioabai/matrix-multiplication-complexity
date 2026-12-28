import MatrixComplexityLean.SeedThinRegime

/-! # Padding to exact products of integral block counts -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Thin
open Construction
open DeltaRule.RectangularRankPowerProgram Rates Real
variable {T A B D H V U Z X Y G K E W S J : ℝ} {f g h l v s : ℕ → ℕ}
    {e : ℕ → Setup} {C : Core}

structure Scales (e : ℕ → Setup) (C : Core) (l s v : ℕ → ℕ)
    (A K Y B D ε : ℝ) : Prop where
  regime : Regime A K Y B D
  slack : 0 < ε
  depth : NatUpper l 0
  rank : ∃ R, NatUpper (fun n => C.r ^ l n) R
  t : NatUpper (fun n => C.t ^ l n) (1-Y+ε)
  a : NatUpper (fun n => C.a ^ l n) (B+ε)
  b : NatUpper (fun n => C.b ^ l n) (D+ε)
  outer : NatUpper s (1-K/2+4*ε)
  small : NatUpper v (A-D+2*ε)
  u : NatUpper (fun n => C.u (l n) (s n)) (Y-B+5*ε)
  d : NatUpper (fun n => C.d (l n) (v n)) (A+3*ε)
  low : NatUpper (fun n => C.low (l n) (s n)) (Y+6*ε)
  total : NatUpper (fun n => C.total (l n) (s n)) (1+7*ε)
  poly : ∃ B, NatUpper (fun n => (e n).s) B
  fit : ∀ᶠ n in atTop, (e n).p ≤ C.total (l n) (s n) ∧ (e n).q ≤ C.total (l n) (s n) ∧
    (e n).d ≤ C.d (l n) (v n) ∧ C.normReq ^ l n ≤ (e n).need ∧ C.innerReq ^ l n ≤ (e n).need

theorem round (hr : Regime A K Y B D) (h : Shape e 1 A 1 K) (he : 0 < ε) (hu : ε < 1) :
    ∃ C l s v, Scales e C l s v A K Y B D ε := by
  obtain ⟨C,l,t,a,b,z,H,ht,ha,hb,hz⟩ := hr.choose h.k he hu
  have hs := side_growth (show 0 ≤ 1-K/2+4*ε by linarith [hr.high,hr.pos])
  have hv := side_growth (show 0 ≤ A-D+2*ε by linarith [hr.ca])
  have hu' := grows_mul H.split hs
  have hd := grows_mul H.mid hv
  have hl := grows_mul H.rows hu'
  have ht' := grows_mul H.outer hl
  refine ⟨C,l,_,_,hr,he,H.depth,H.rank,H.outer.upper.weaken ht.2,H.rows.upper.weaken ha.2,
    H.mid.upper.weaken hb.2,hs.upper,hv.upper,hu'.upper.weaken ?_,hd.upper.weaken ?_,
    hl.upper.weaken ?_,ht'.upper.weaken ?_,h.poly,?_⟩
  · linarith [hz.2]
  · linarith [hb.2]
  · linarith [hz.2,ha.2]
  · linarith [hz.2,ha.2,ht.2]
  have h₁ : 1 < t+(a+(z+(1-K/2+4*ε))) := by linarith [ht.1,ha.1,hz.1]
  filter_upwards [grows_lt h.p ht' h₁,grows_lt h.q ht' h₁,
    grows_lt h.d hd (by linarith [hb.1]),H.norm,H.inner] with n hp hq hd hn hi
  exact ⟨hp.le,hq.le,hd.le,hn,hi⟩

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
