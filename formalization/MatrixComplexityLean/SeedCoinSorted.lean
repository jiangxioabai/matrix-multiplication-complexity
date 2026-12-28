import MatrixComplexityLean.SeedFirstCriterion
import MatrixComplexityLean.SeedSquare

/-! # The first r shortest transcripts in any finite subcollection -/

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
variable {a b c t u x y z η B D E G H J K M S T U V W X Y Z : ℝ}
    {s t₀ : Finset A} {f : A → ℕ}

theorem shortest (s : Finset A) (f : A → ℕ) (h : r ≤ s.card) :
    ∃ t ⊆ s, t.card = r ∧ ∀ i ∈ t, ∀ j ∈ s \ t, f i ≤ f j := by
  induction r generalizing s with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    obtain ⟨i,hi,hm⟩ := Finset.exists_min_image s f (Finset.card_pos.mp (by omega))
    have hs := Finset.card_erase_of_mem hi
    obtain ⟨t,ht,hc,hg⟩ := ih (s.erase i) (by omega)
    have h₁ := ht.trans (Finset.erase_subset _ _)
    have h₂ : i ∉ t := fun h => Finset.notMem_erase i _ (ht h)
    refine ⟨insert i t,Finset.insert_subset hi h₁,by simp [h₂,hc],?_⟩
    intro a ha b hb
    obtain ⟨h₃,h₄⟩ := Finset.mem_sdiff.mp hb
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact hm _ h₃
    exact hg a ha _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
      ⟨fun e => h₄ (Finset.mem_insert.mpr (.inl e)),h₃⟩,
      fun e => h₄ (Finset.mem_insert.mpr (.inr e))⟩)

def prob (n : ℕ) := ((2:ℝ)^n)⁻¹

def mass (s : Finset A) (f : A → ℕ) : ℝ := ∑ i ∈ s, prob (f i)
def pay (s : Finset A) (f : A → ℕ) (g : A → ℝ) : ℝ := ∑ i ∈ s, prob (f i)*g i

theorem prob_pos (n : ℕ) : 0 < prob n := by unfold prob; positivity

theorem prob_anti (h : n ≤ m) : prob m ≤ prob n :=
  inv_anti₀ (by positivity : 0 < (2:ℝ)^n) (pow_le_pow_right₀ (by norm_num) h)

theorem prob_step (n : ℕ) : prob (n+1) = prob n / 2 := by
  rw [prob,prob,pow_succ]
  field_simp

theorem entropy_anti (hn : 1 ≤ n) (h : n ≤ m) : prob m * m ≤ prob n * n := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m h ih =>
    apply le_trans _ ih
    rw [prob_step,Nat.cast_add,Nat.cast_one]
    have h₀ : (1:ℝ) ≤ m := by exact_mod_cast (hn.trans h)
    nlinarith [prob_pos m]

theorem mass_mono (h : t₀ ⊆ s) (f : A → ℕ) : mass t₀ f ≤ mass s f :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => (prob_pos _).le

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
