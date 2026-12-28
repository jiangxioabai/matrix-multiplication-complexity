import MatrixComplexityLean.SeedThinCoherentBudget

/-! # Theorem 7.3, two real tests of degree at most two in the claim -/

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

def Paired (ρ : Rules ℝ) (e : ℕ → Setup) (G W : ℝ) :=
  Close (fun n g t => System ρ (Fin (e n).s) (e n).p (e n).d (e n).q g t (e n).ε) G W

theorem Paired.implements {ρ : Rules ℝ} (h : Paired ρ e G W) : Rates.Joint ρ e G W := by
  obtain ⟨g,t,hg,ht,hp⟩ := h
  exact ⟨g,fun n => t n+2,hg,ht,hp.mono fun n hn => hn.implements (e n).he⟩

theorem thin_verifier (ρ : Rules ℝ) (h : Shape e 1 A 1 K) (hr : Regime A K Y B D) :
    Paired ρ e (bound A K Y B D) (max 2 (bound A K Y B D)) := by
  apply diagonal hr.covers.pos (hr.covers.pos.trans (le_max_right _ _))
  intro ε he hu
  obtain ⟨C,l,s,v,hs⟩ := round hr h he hu
  refine ⟨_,_,hs.nonlinear,hs.totalCost,?_⟩
  filter_upwards [hs.fit] with n hn
  exact C.solve _ _ _ ρ _ hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
