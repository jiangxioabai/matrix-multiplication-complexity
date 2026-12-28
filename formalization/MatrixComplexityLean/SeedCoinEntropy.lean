import MatrixComplexityLean.SeedCoinSorted

/-! # A dyadic entropy bound via the shortest accepting paths -/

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

def Light (s : Finset A) (f : A → ℕ) (r : ℕ) (ε : ℝ) :=
  ∀ t ⊆ s, t.card ≤ r → mass t f ≤ ε

theorem Light.pivot (h : Light s f r ε) (hr : 1 ≤ r) (he : ε < 1) (hd : 0 < δ)
    (hm : ε+δ ≤ mass s f) :
    ∃ i ∈ s, (r:ℝ)*prob (f i) ≤ ε ∧
      (δ+r*prob (f i))*f i ≤ pay s f (fun i => f i) := by
  have hs : r < s.card := lt_of_not_ge fun hh => by linarith [h _ (Finset.Subset.refl s) hh]
  obtain ⟨t,ht,hc,hg⟩ := shortest s f hs.le
  have ht' := h _ ht hc.le
  have hne : (s \ t).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset ht]; omega)
  obtain ⟨i,hi,hl⟩ := Finset.exists_min_image _ f hne
  have h₁ : (r:ℝ)*prob (f i) ≤ mass t f := by
    simpa [mass,hc] using
      (Finset.sum_le_sum fun j hj => prob_anti (hg j hj i hi))
  refine ⟨i,(Finset.mem_sdiff.mp hi).1,h₁.trans ht',?_⟩
  have h₂ (j) (hj : j ∈ t) : 1 ≤ f j := by
    have hp := (mass_mono (Finset.singleton_subset_iff.mpr hj) f).trans_lt (ht'.trans_lt he)
    by_contra! hh
    have hj' : f j = 0 := by omega
    simp [mass,hj',prob] at hp
  have h₃ : (r:ℝ)*prob (f i)*f i ≤ pay t f (fun j => f j) := by
    simpa [pay,hc,mul_assoc] using
      (Finset.sum_le_sum fun j hj => entropy_anti (h₂ j hj) (hg j hj i hi))
  have h₄ : δ ≤ mass (s \ t) f := by
    have hh : mass (s \ t) f + mass t f = mass s f :=
      Finset.sum_sdiff ht
    linarith
  rw [add_mul,pay,← Finset.sum_sdiff ht]
  apply add_le_add _ h₃
  apply (mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ (f i:ℝ))).trans
  rw [mass,Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hl _ hj)) (prob_pos _).le

def lg (x : ℝ) := log x/log 2

def price (x ε : ℝ) := lg x + lg (max (log x) (1/ε))

theorem logTwo : 0 < log 2 := log_pos (by norm_num)

theorem lg_prob (n : ℕ) : log (prob n) = -(n:ℝ)*log 2 := by
  rw [prob,log_inv,log_pow,neg_mul]

theorem depth_le (hx : 0 < x) (he : 0 < ε) (h : x*prob n ≤ ε) :
    lg (x/ε) ≤ n := by
  have hh := log_le_log (mul_pos hx (prob_pos n)) h
  rw [log_mul hx.ne' (prob_pos n).ne',lg_prob] at hh
  rw [lg,div_le_iff₀ logTwo,log_div hx.ne' he.ne']
  linarith

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
