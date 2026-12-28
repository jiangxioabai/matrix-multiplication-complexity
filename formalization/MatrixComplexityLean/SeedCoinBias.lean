import MatrixComplexityLean.SeedCoinSorted

/-! # Sampling an arbitrary dyadic bias from fair bits -/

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

inductive Flip
  | stop (b : Bool)
  | read (left right : Flip)

namespace Flip

def hit : Flip → ℝ
  | .stop true => 1
  | .stop false => 0
  | .read l r => (hit l + hit r)/2

def mean : Flip → ℝ
  | .stop _ => 0
  | .read l r => 1+(mean l+mean r)/2

def length : Flip → ℕ
  | .stop _ => 0
  | .read l r => max (length l) (length r) + 1

theorem range (t : Flip) : 0 ≤ t.hit ∧ t.hit ≤ 1 := by
  induction t with
  | stop b => cases b <;> simp [hit]
  | read l r hl hr => rw [hit]; constructor <;> linarith

theorem possible (h : m ≤ 2^n) :
    ∃ t : Flip, t.hit = m/(2:ℝ)^n ∧ t.mean ≤ 2 ∧ t.length ≤ n := by
  induction n generalizing m with
  | zero =>
    rw [pow_zero] at h
    interval_cases m
    · exact ⟨.stop false,by simp [hit,mean,length]⟩
    exact ⟨.stop true,by simp [hit,mean,length]⟩
  | succ n ih =>
    rw [pow_succ] at h
    rcases le_total m (2^n) with hm|hm
    · obtain ⟨u,hu,hv,hw⟩ := ih hm
      refine ⟨.read u (.stop false),?_,?_,?_⟩
      · simp [hit,hu,pow_succ,div_div]
      · simp only [mean]; linarith
      simp [length,hw]
    obtain ⟨u,hu,hv,hw⟩ := ih (show m-2^n ≤ 2^n by omega)
    refine ⟨.read u (.stop true),?_,?_,?_⟩
    · rw [hit,hu,hit,Nat.cast_sub hm,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
      field_simp
      ring
    · simp only [mean]; linarith
    simp [length,hw]

theorem approx (hx : 0 ≤ x) (hu : x ≤ 1) (hn : prob n ≤ η) :
    ∃ t : Flip, x ≤ t.hit ∧ t.hit ≤ x+η ∧ t.mean ≤ 2 ∧ t.length ≤ n := by
  let y := x*(2:ℝ)^n
  have hy : 0 ≤ y := by unfold y; positivity
  have h : ⌈y⌉₊ ≤ 2^n := by
    rw [Nat.ceil_le]
    push_cast
    exact mul_le_of_le_one_left (by positivity) hu
  obtain ⟨t,ht,hm,hl⟩ := possible h
  refine ⟨t,?_,?_,hm,hl⟩
  · rw [ht,le_div_iff₀ (by positivity)]
    exact Nat.le_ceil y
  rw [ht]
  apply le_trans _ (add_le_add_right hn _)
  rw [div_le_iff₀ (by positivity),add_mul,prob,inv_mul_cancel₀ (by positivity)]
  exact (Nat.ceil_lt_add_one hy).le

end Flip

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
