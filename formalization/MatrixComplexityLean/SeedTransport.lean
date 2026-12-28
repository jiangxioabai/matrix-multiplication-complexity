import MatrixComplexityLean.SeedSimulation

/-! # Execution and directional differentiation commute with interpretation -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X]

variable [Field F] {o : Alphabet F} {O : Alphabet K} {σ : F →+* K}
  {H : (Y → F) → K → Prop} {a b : Y → F} {u v : K}


theorem Straight.byRow {T : Type} (S : Straight F I T m) (P : Reg I m → Prop)
    (hi : ∀ a, P (.inl a))
    (hg : ∀ i, (∀ j, (S.gate i).left.wt j ≠ 0 → P j) →
      (∀ j, (S.gate i).right.wt j ≠ 0 → P j) → P (.inr i)) : ∀ i, P i := by
  rintro (a|i)
  · exact hi a
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    apply hg
    · rintro (a|j) he
      · exact hi a
      · exact ih j (lt_of_not_ge (fun e => he (S.prior i j e).1))
    · rintro (a|j) he
      · exact hi a
      · exact ih j (lt_of_not_ge (fun e => he (S.prior i j e).2))

namespace Simulation

variable (h : Simulation σ o O H) {T : Type} [Fintype T] (S : Straight F I T m)
  {x z : Y → I → F} {k d : I → K} (hx : ∀ i, H (fun y => x y i) (k i))

include h hx

theorem run (i : Reg I m) :
    H (fun y => S.run (RingHom.id F) o (x y) i) (S.run σ O k i) := by
  induction i using S.byRow with
  | hi a => exact hx a
  | hg i hl hr =>
    simp_rw [S.out]
    exact h.act _ (h.app _ hl) (h.app _ hr)

theorem res (i : T) : H (fun y => S.res (RingHom.id F) o (x y) i) (S.res σ O k i) :=
  h.app (S.test i) (fun j _ => h.run S hx j)

theorem forward (hz : ∀ i, H (fun y => z y i) (d i)) (i : Reg I m) :
    H (fun y => S.forward (RingHom.id F) o (x y) (z y) i) (S.forward σ O k d i) := by
  induction i using S.byRow with
  | hi a => exact hz a
  | hg i hl hr =>
    simp_rw [S.forward_out]
    have ha := fun j => h.run S hx j
    exact h.rate _ (h.app (S.gate i).left (fun j _ => ha j))
      (h.app (S.gate i).right (fun j _ => ha j)) (ha _) (h.lin _ hl) (h.lin _ hr)

theorem diff (hz : ∀ i, H (fun y => z y i) (d i)) (i : T) :
    H (fun y => S.diff (RingHom.id F) o (x y) (z y) i) (S.diff σ O k d i) :=
  h.lin (S.test i) (fun j _ => h.forward S hx hz j)

theorem force (i : I) : H (fun y => S.force (RingHom.id F) o (x y) i) (S.force σ O k i) := by
  have hb (j : I) : H (fun _ => basisV F i j) (basisV K i j) := by
    by_cases e : i=j
    · simpa [basisV,e] using h.const 1
    · simpa [basisV,e] using h.const 0
  exact h.sum _ fun j => h.mul (h.res S hx j) (h.diff S hx hb j)

end Simulation

end MatrixComplexity.LimitedRandomness
