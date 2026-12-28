import MatrixComplexityLean.SeedCoinEntropy

/-! # Lower bounds for mean and maximum bit length, Lemma E.1 -/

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
theorem price_small (hx : 1 < x) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (h : x*prob n ≤ ε) : δ*price x ε ≤ (δ+x*prob n)*n := by
  have hx' := zero_lt_one.trans hx
  have hy := mul_pos hx' (prob_pos n)
  have hw := log_pos hx
  have hv := log_nonpos hy.le (h.trans hu)
  have hh : log (x*prob n) = log x - (n:ℝ)*log 2 := by
    rw [log_mul hx'.ne' (prob_pos n).ne',lg_prob]; ring
  have h₂ : log x ≤ n*log 2 := by linarith
  unfold price lg
  rw [← add_div,← mul_div_assoc,div_le_iff₀ logTwo]
  rcases le_total (log x) (1/ε) with ht|ht
  · rw [max_eq_right ht,one_div,log_inv]
    have h₁ := log_le_log hy h
    have h₃ := mul_le_mul_of_nonneg_left (show log x - log ε ≤ n*log 2 by linarith) hd.le
    linarith [mul_nonneg hy.le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) logTwo.le)]
  rw [max_eq_left ht]
  have h₁ := log_le_sub_one_of_pos (mul_pos hy hw)
  rw [log_mul hy.ne' hw.ne'] at h₁
  have h₃ := calc
    δ*(log (x*prob n) + log (log x)) ≤ δ*(x*prob n*log x) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    _ ≤ x*prob n*log x := mul_le_of_le_one_left (mul_pos hy hw).le hd'
    _ ≤ x*prob n*(n*log 2) := mul_le_mul_of_nonneg_left h₂ hy.le
  rw [hh] at h₃
  linarith

theorem Light.lower (h : Light s f r ε) (hr : 1 < r) (he : 0 < ε) (hu : ε < 1)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hm : ε+δ ≤ mass s f) :
    δ*price r ε ≤ pay s f (fun i => f i) ∧ ∃ i ∈ s, lg (r/ε) ≤ f i := by
  obtain ⟨i,hi,hx,hp⟩ := h.pivot hr.le hu hd hm
  have h₁ : (1:ℝ) < r := by exact_mod_cast hr
  exact ⟨(price_small h₁ he hu.le hd hd' hx).trans hp,
    i,hi,depth_le (by positivity) he hx⟩

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
