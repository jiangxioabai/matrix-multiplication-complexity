import MatrixComplexityLean.SeedAffineWitness

/-! # Cost bounds in restricted classes, for both risk measures -/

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

theorem Shape.total_rate (h : Shape e P D Q K) :
    NatUpper (fun n => (e n).total) (max (input P D Q) (compression P D Q K)) := by
  obtain ⟨B,hb⟩ := h.poly
  have ha : NatUpper (fun n => (e n).prepare) (input P D Q) :=
    encode_rate (d:=fun n => (e n).d) (padded_upper h.p h.q h.k) h.d.upper
      (padded_upper h.q h.p h.k) (bits_rate hb)
  have hr : NatUpper (fun n => (e n).rows) (LimitedRandomness.cut P Q (area P Q K)) :=
    (length_rate h.p h.q h.k).upper
  have hc : NatUpper (fun n => (e n).cols) (LimitedRandomness.cut Q P (area P Q K)) :=
    h.rev.upper
  have hl := hr.mul hc
  rw [cut_sum h.fits] at hl
  have ht : area P Q K ≤ input P D Q := h.fits.trans (le_max_right _ _)
  exact ((ha.weaken (le_max_left _ _)).add (h.gate_rate.weaken (le_max_right _ _))).add
    (hl.weaken (ht.trans (le_max_left _ _)))

theorem affine_upper (h : Shape e P D Q K) :
    Both linearClass e (compression P D Q K) (max (input P D Q) (compression P D Q K)) := by
  exact ⟨_,_,h.gate_rate,h.total_rate,Eventually.of_forall fun n => affine_plan _⟩

theorem InClass.gates {T : ClassOfTests} (h : InClass T e .work b X) :
    InClass T e .gates b X := by
  obtain ⟨f,hf,h⟩ := h
  refine ⟨_,hf,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨A,ht,ha,hb⟩ := hn
  refine ⟨A,ht,ha,fun x => ?_⟩
  have hg (i) : Use.read .gates (A i x) ≤ Use.read .work (A i x) :=
    Nat.cast_le.mpr (gates_le (ha.computes i) le_rfl x (mem_univ _))
  cases b with
  | worst => exact fun i => (hg i).trans (hb x i)
  | mean => exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i)
      ((uniform _).pos i)).trans (hb x)

variable {T : ClassOfTests}

theorem InClass.unrestricted (h : InClass T e u b X) : Achievable Model e u b X := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨f,hf,?_⟩
  filter_upwards [he] with n hn
  obtain ⟨A,_,ha,hb⟩ := hn
  exact ⟨A,ha,hb⟩

theorem InClass.sliced (h : InClass linearClass e u b X) : InClass sliceClass e u b X := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨f,hf,?_⟩
  filter_upwards [he] with n hn
  obtain ⟨A,ht,ha,hb⟩ := hn
  exact ⟨A,(by simpa only [size,Fintype.card_fin] using! ha.sliced (e n).hp (e n).hq (e n).he ht),ha,hb⟩

theorem Both.attains (h : Both T e G B) (b : Risk) (hx : G ≤ X) (hy : B ≤ Y) :
    InClass T e .gates b X ∧ InClass T e .work b Y := by
  obtain ⟨g,t,hg,ht,hp⟩ := h
  refine ⟨⟨_,hg.weaken hx,?_⟩,⟨_,ht.weaken hy,?_⟩⟩
  · filter_upwards [hp] with n hn
    obtain ⟨A,ha,hA,hb,_⟩ := hn
    exact ⟨A,ha,⟨hA.computes,fun x hx => (e n).one.trans (hA.complete _ hx),hA.sound⟩,
      Bounded.worst (u:=.gates) (fun x i => Nat.cast_le.mpr (hb i x)) b⟩
  filter_upwards [hp] with n hn
  obtain ⟨A,ha,hA,_,hb⟩ := hn
  exact ⟨A,ha,⟨hA.computes,fun x hx => (e n).one.trans (hA.complete _ hx),hA.sound⟩,
    Bounded.worst (u:=.work) (fun x i => Nat.cast_le.mpr (hb i x)) b⟩

end Rates

end Machines

end MatrixComplexity.LimitedRandomness
