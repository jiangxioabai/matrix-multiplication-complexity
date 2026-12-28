import MatrixComplexityLean.SeedCoinMatching

/-! # The inverse tradeoff of Theorem E.3, for gates and for all operations -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Coin
open Deck Construction Rates Real
open DeltaRule.RectangularRankPowerProgram
variable {a b c t u x y z η B D E G H J K M S T U V W X Y Z : ℝ}
    {s t₀ : Finset A} {f : A → ℕ}
variable {e w g : ℕ → ℝ} {j₀ : ℕ → ℕ}

theorem ordered {R : Rules ℝ} {U : Set (I → ℝ)} {V : Bank ℝ I}
    (h : History R U V m n) : m ≤ n := by
  induction h with
  | empty => exact le_rfl
  | step _ st ih => cases st <;> omega
  | test => omega

theorem Tape.gates_le (P : Tape A p d q) (i : A) : P.gates i ≤ P.work i := by
  obtain ⟨_,ht⟩ := P.path i
  exact ordered ht

theorem Tape.Mean.gate_bound {P : Tape A p d q} (h : P.Mean P.work B) :
    P.Mean P.gates B := by
  intro x s hs
  apply le_trans _ (h x s hs)
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (P.gates_le i)) (prob_pos _).le

def WorkNecessary (w e : ℕ → ℝ) (K β G : ℝ) :=
  ∀ g : ℕ → ℝ, Admissible g G → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ {A : Type} [Countable A] (P : Tape A n n n),
      P.Valid (w n) (e n) → P.Mean P.work (g n) →
        (∀ B, P.Mean P.depth B → ((w n-e n)*(K+β)-δ)*lg n ≤ B) ∧
        (∀ B, P.Limit P.depth B → (K+β-δ)*lg n ≤ B)

theorem Necessary.total (h : Necessary w e K β G) : WorkNecessary w e K β G := by
  intro g hg δ hd
  filter_upwards [h g hg δ hd] with n hn
  intro A inst P hv hP
  exact hn P hv hP.gate_bound

theorem inverse_tradeoff (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (hs : Schedule w e β) (hl : 1 ≤ G) (hu : G < rankOmega 1 1 1) :
    ∃! K, K ∈ Ioc (0:ℝ) 2 ∧ cost K = G ∧ Necessary w e K β G ∧
      Sufficient w e K β G (max 2 G) ∧
      (2 ≤ G → WorkNecessary w e K β G ∧ Sufficient w e K β G G) := by
  obtain ⟨K,⟨hk,hg⟩,hu'⟩ := inverse hl hu
  subst G
  have hb := converse hardy top hs hk.1 hk.2
  have ha := sufficient hs hk.1
  refine ⟨K,⟨hk,rfl,hb,ha,fun ht => ⟨hb.total,?_⟩⟩,fun y hy => hu' y ⟨hy.1,hy.2.1⟩⟩
  rwa [max_eq_right ht] at ha

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
