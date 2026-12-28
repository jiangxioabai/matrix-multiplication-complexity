import MatrixComplexityLean.SeedFibreSandwich
import MatrixComplexityLean.SeedAffineRates

/-! # All aspect ratios and both cost conventions under (12) -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Rates
open Deck Construction Real DeltaRule.RectangularRankPowerProgram
variable {F : Type} [RCLike F] {R : Rules F} {e : ℕ → Setup}
    {P D Q H X Y Z K G B : ℝ}
    {u : Use} {b : Risk}


def measuredClass : ClassOfTests := fun z A => Measured Model A z.need

structure ClassRates (T : ClassOfTests) (e : ℕ → Setup) (G B : ℝ) : Prop where
  joint : Both T e G B
  gates : ∀ b X, InClass T e .gates b X ↔ G ≤ X
  total : ∀ b X, InClass T e .work b X ↔ B ≤ X

theorem class_rates {T : ClassOfTests} (h : Shape e P D Q K)
    (hu : Both T e (compression P D Q K) (max (input P D Q) (compression P D Q K)))
    (hl : ∀ b X, InClass T e .gates b X → compression P D Q K ≤ X) :
    ClassRates T e (compression P D Q K) (max (input P D Q) (compression P D Q K)) := by
  refine ⟨hu,fun b X => ⟨hl b X,fun hx => (hu.attains b hx le_rfl).1⟩,?_⟩
  intro b X
  exact ⟨fun hx => max_le (access_rate real_smooth rfl h hx.unrestricted) (hl b X hx.gates),
    fun hx => (hu.attains b le_rfl hx).2⟩

theorem measured_upper (h : Shape e P D Q K) :
    Both measuredClass e (compression P D Q K) (max (input P D Q) (compression P D Q K)) := by
  obtain ⟨g,t,hg,ht,hp⟩ := affine_upper h
  refine ⟨_,_,hg,ht,?_⟩
  filter_upwards [hp] with n hn
  obtain ⟨A,ha,hA⟩ := hn
  exact ⟨A,(by simpa only [size,Fintype.card_fin] using! hA.1.measured (e n).he ha),hA⟩

theorem rectangular_measured (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (dim : Dimension.Frontier) (h : Shape e P D Q K) :
    ClassRates measuredClass e (compression P D Q K) (max (input P D Q) (compression P D Q K)) := by
  apply class_rates h (measured_upper h)
  intro b X hx
  apply slice_lower (b:=b) hardy top h
  obtain ⟨f,hf,he⟩ := hx
  refine ⟨_,hf,?_⟩
  filter_upwards [he] with n hn
  obtain ⟨A,ht,ha,hb⟩ := hn
  exact ⟨A,Measured.sliced dim rfl (e n).hp (e n).hq (e n).hk ht,ha,hb⟩

end Rates

end Machines

end MatrixComplexity.LimitedRandomness
