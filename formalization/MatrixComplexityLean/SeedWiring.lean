import MatrixComplexityLean.SeedMachines

/-! # Straight-line preparation with exact counters and free register reuse -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Construction
variable [RCLike F] {R : Rules F} {P Q B C : Bank F I} {f g : Signal F I}
  {out : (I → F) → Bill} {u₁ u₂ v₁ v₂ : ℕ}


inductive Prep (R : Rules F) (P : Bank F I) : Bank F I → ℕ → ℕ → Prop
  | done : Prep R P P 0 0
  | step {Q B : Bank F I} {m n a b : ℕ} : Prep R P Q m n → Step R univ Q B a b →
      Prep R P B (m+a) (n+b)

theorem stepMore (h : Step R univ P Q m n) (hs : P ⊆ B) :
    ∃ C, Q ⊆ C ∧ Step R univ B C m n := by
  cases h with
  | add hf hg => exact ⟨_,insert_subset_insert hs,.add (hs hf) (hs hg)⟩
  | sub hf hg => exact ⟨_,insert_subset_insert hs,.sub (hs hf) (hs hg)⟩
  | gate op hf hg hv => exact ⟨_,insert_subset_insert hs,.gate op (hs hf) (hs hg) hv⟩
  | plus h hf hg => exact ⟨_,insert_subset_insert hs,.plus h (hs hf) (hs hg)⟩
  | scale c h hf => exact ⟨_,insert_subset_insert hs,.scale c h (hs hf)⟩

theorem Prep.sub (h : Prep R P Q m n) : P ⊆ Q := by
  induction h with
  | done => exact Subset.rfl
  | step _ st ih => cases st <;> exact ih.trans (subset_insert _ _)

theorem Prep.more (h : Prep R P Q m n) (hs : P ⊆ B) :
    ∃ C, Q ⊆ C ∧ Prep R B C m n := by
  induction h with
  | done => exact ⟨B,hs,.done⟩
  | step _ st ih =>
    obtain ⟨E,he,hp⟩ := ih
    obtain ⟨L,hl,ht⟩ := stepMore st he
    exact ⟨L,hl,hp.step ht⟩

theorem Prep.join (h : Prep R P Q m n) (ht : Prep R Q C a b) :
    Prep R P C (m+a) (n+b) := by
  induction ht with
  | done => exact h
  | step _ st ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact ih.step st

theorem Prep.emit (h : Prep R P Q m n) (ht : Tree R out univ Q (a+m) (b+n)) :
    Tree R out univ P a b := by
  induction h with
  | done => exact ht
  | step _ st ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc] at ht
    exact ih (.step st ht)

/-- The target bank lists just the required outputs. Intermediate
registers can be kept throughout the continuation. -/
def Can (R : Rules F) (P : Bank F I) (m n : ℕ) (Q : Bank F I) :=
  ∃ B a b, a ≤ m ∧ b ≤ n ∧ Prep R P B a b ∧ Q ⊆ B

end Construction

end Machines

end MatrixComplexity.LimitedRandomness
