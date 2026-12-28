import MatrixComplexityLean.SeedPriceMerge

/-! # Per-history cover of dependencies of all registers and comparison outcomes -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Accounting
open Deck Geometry
variable {C H : Finset (Finset I)} {s t : Finset I}
  {U : Set (I → ℝ)} {P Q : Bank ℝ I} {f g : Signal ℝ I}

theorem connected.binary (hc : connected P C) (hf : f ∈ P) (hg : g ∈ P) (op : ℝ → ℝ → ℝ) :
    ∃ H, Coarser C H ∧ weight H ≤ weight C+1 ∧
      connected (insert (fun x => op (f x) (g x)) P) H := by
  obtain ⟨s,hs,h₁⟩ := hc f hf
  obtain ⟨t,ht,h₂⟩ := hc g hg
  refine ⟨_,join_mono _ _ _,join_charge hs ht,?_⟩
  rintro v (rfl|hh)
  · refine ⟨s∪t,Finset.mem_insert_self _ _,?_⟩
    exact fun x y he => congrArg₂ op (h₁.more Finset.subset_union_left x y he)
      (h₂.more Finset.subset_union_right x y he)
  exact hc.more (join_mono _ _ _) _ hh

theorem combine (hc : connected P C) (hs : Step (realRules false) U P Q m n) :
    ∃ H, Coarser C H ∧ weight H ≤ weight C+n ∧ connected Q H := by
  cases hs with
  | add hf hg => exact hc.binary hf hg (· + ·)
  | sub hf hg => exact hc.binary hf hg (· - ·)
  | gate op hf hg _ => exact hc.binary hf hg (op.act realOps)
  | plus h _ _ | scale _ h _ => simp [realRules] at h

theorem groups [Fintype I] (h : History (realRules false) U P m n) :
    ∃ C : Finset (Finset I), weight C ≤ n ∧ connected P C ∧ localRule U C := by
  induction h with
  | empty =>
    let C := insert (∅ : Finset I) (Finset.univ.image fun i => ({i}:Finset I))
    refine ⟨C,?_,?_,fun _ _ => mem_univ _⟩
    · apply le_of_eq
      apply Finset.sum_eq_zero
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl|hs
      · simp
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
      simp
    rintro _ (⟨i,rfl⟩|⟨v,rfl⟩)
    · exact ⟨{i},by simp [C],fun x y he => he i (by simp)⟩
    exact ⟨∅,Finset.mem_insert_self _ _,fun _ _ _ => rfl⟩
  | step _ st ih =>
    obtain ⟨C,hw,hc,hu⟩ := ih
    obtain ⟨H,hh,hw',hg⟩ := combine hc st
    exact ⟨H,by omega,hg,hu.more hh⟩
  | test _ hf hg _ ih =>
    obtain ⟨C,hw,hc,hu⟩ := ih
    obtain ⟨s,hs,h₁⟩ := hc _ hf
    obtain ⟨t,ht,h₂⟩ := hc _ hg
    have he := join_mono C s t
    refine ⟨_,(join_charge hs ht).trans (Nat.add_le_add_right hw 1),hc.more he,?_⟩
    intro y hy
    obtain ⟨x,hx,ha⟩ := hy (s∪t) (Finset.mem_insert_self _ _)
    refine ⟨hu.more he y (fun v hv => ?_),?_⟩
    · obtain ⟨z,hz,h⟩ := hy v hv
      exact ⟨z,hz.1,h⟩
    rw [← h₁.more Finset.subset_union_left _ _ ha,← h₂.more Finset.subset_union_right _ _ ha]
    exact hx.2

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
