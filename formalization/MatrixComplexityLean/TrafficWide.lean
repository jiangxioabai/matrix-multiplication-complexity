import MatrixComplexityLean.TrafficRates
import MatrixComplexityLean.TrafficIndependentFinite

/-! # Finite traffic of the streamed chunk algorithm -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

open AsymptoticCosts DeltaRule
open MemoryRecomputationAttention (SortedFormula)
variable {x y z α' β γ τ : ℝ} {F G U V W A B C L T P : ℕ → ℕ}

theorem ceiling_count (hn : 1 ≤ n) (hd : 1 ≤ d) (hm : 12*d ≤ M) :
    ∃ b h, 1 ≤ b ∧ n ≤ b*h ∧ b*h ≤ 2*n ∧ 6*h*d+4 ≤ M ∧
      b*M ≤ 2*M+24*n*d := by
  let h := min n (M/(12*d))
  let b := n/h+1
  have hp : 1 ≤ h := le_min hn (Nat.div_pos hm (by omega))
  have h₁ := Nat.div_mul_le_self n h
  have h₂ := Nat.mod_add_div n h
  have h₃ := Nat.mod_lt n hp
  have hh : h ≤ n := min_le_left _ _
  have hu : h*(12*d) ≤ M := (Nat.mul_le_mul_right _ (min_le_right _ _)).trans
    (Nat.div_mul_le_self M _)
  refine ⟨b,h,Nat.succ_pos _,by unfold b; nlinarith,by unfold b; nlinarith,by nlinarith,?_⟩
  by_cases h' : n ≤ M/(12*d)
  · have he : h = n := min_eq_left h'
    rw [show b = 2 by unfold b;rw [he,Nat.div_self (by omega)]]
    omega
  have he : h = M/(12*d) := min_eq_right (le_of_not_ge h')
  have hl : M ≤ h*(24*d) := by
    have hs := Nat.mod_lt M (by omega : 0 < 12*d)
    have h4 := Nat.mod_add_div M (12*d)
    rw [← he] at h4
    nlinarith [Nat.mul_le_mul_right d hp]
  have hk := (Nat.mul_le_mul_left (n/h) hl).trans
    (by rw [← mul_assoc];exact Nat.mul_le_mul_right _ h₁ : _ ≤ n*(24*d))
  unfold b
  nlinarith

theorem stream_finite (hn : 1 ≤ n) (hd : 1 ≤ d) (hm : 12*d ≤ M) :
    (cost (attention n d M):ℝ) ≤ 600*((n:ℝ)*d + (n:ℝ)^2*(d:ℝ)^2/M) := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨b,h,hb,hn',he,hs,hb'⟩ := ceiling_count hn hd hm
  have h1 : streamCost n d b h ≤ 24*b*n*d := by
    unfold streamCost
    have ht : b*n ≤ b*n*d := Nat.le_mul_of_pos_right _ hd
    have hy : n ≤ b*n := by nlinarith
    nlinarith [Nat.mul_le_mul_right (6*b*d) he]
  have h2 : cost (attention n d M) * M ≤ (2*M+24*n*d)*(24*n*d) := by
    apply (Nat.mul_le_mul_right M ((stream_bound hn' hd hs).bound.trans h1)).trans
    exact (show 24*b*n*d*M=b*M*(24*n*d) by ring).le.trans (Nat.mul_le_mul_right _ hb')
  have h3 : (cost (attention n d M):ℝ)*M ≤ (2*(M:ℝ)+24*n*d)*(24*n*d) := by exact_mod_cast h2
  have hm0 : 0 < (M:ℝ) := Nat.cast_pos.mpr (by omega)
  apply le_of_mul_le_mul_right _ hm0
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ hm0.ne']
  nlinarith [show 0 ≤ (n:ℝ)*(d:ℝ)*M by positivity,show 0 ≤ (n:ℝ)^2*(d:ℝ)^2 by positivity]

theorem stream_sharp {M : ℕ → ℕ} (hm : Capacity M μ) (ha : 0 < α) (hμ : 2*α ≤ μ) :
    ∀ᶠ n : ℕ in atTop, (attCost α M n:ℝ) ≤
      600*((n:ℝ)*side α n + (n:ℝ)^2*(side α n:ℝ)^2/M n) := by
  have h := (hm.rate.div (side_growth ha.le)).tendsto (by linarith : 0 < μ-α)
  filter_upwards [eventually_ge_atTop 1,h.eventually_ge_atTop 12] with n hn hh
  have hd := side_pos α hn
  exact stream_finite hn hd (by exact_mod_cast (le_div_iff₀ (Nat.cast_pos.mpr hd)).mp hh)

end MatrixComplexity.Communication
