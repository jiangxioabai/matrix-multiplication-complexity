import MatrixComplexityLean.TopComparisonCost

/-! # Exact Batched Top-1 Prediction Is as Hard as Matrix Multiplication

The rational and extended upper bounds below use one tree at each size.
The budgets account for arithmetic work and the tests on that same tree.
The comparison minimum permits arbitrary finite decoded set representations
for unordered lists. The lower bounds apply uniformly to those readouts.
-/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]

open AsymptoticCosts DeltaRule

variable {C R n d k : ℕ} {a : ℝ}

theorem rational_joint (h1 : FastProductTree C) (h2 : FastBinaryConvolution C)
    (alon : AlonSignConditions) (aks : AKS R) (hR : 0 < R) (ha : 0 < a) (hu : a ≤ 1)
    (M : ℕ → Mode) (h : ∀ᶠ n in atTop, (M n).Valid n) :
    PowerGrowth (fun n => (queries n (side a n) (M n):ℝ)) (1+a) ∧
    PowerGrowth (fun n => (sortTotal C R n (side a n):ℝ)) (rankOmega 1 a 1) ∧
    ∀ᶠ n in atTop, attainable n (side a n) (M n) true
      (sortTotal C R n (side a n)) (35*R*(n*side a n)*bits n^2) := by
  refine ⟨comparison_exponent h1 h2 alon aks ha hu M h,sort_total_rate C R hR ha.le,?_⟩
  filter_upwards [h,widths ha hu] with n hm hw
  have htn := tests_explicit (show 0 < n by omega) (show 0 < side a n by omega) R
  have up {Y : Type} {F : Data (Batch n n (side a n)) → Data Y}
      (hs : Fits true univ F (sortTotal C R n (side a n)) (sortingTests R n (side a n))) :
      Fits true univ F (sortTotal C R n (side a n)) (35*R*(n*side a n)*bits n^2) := by
    obtain ⟨T,ht,hf,hg,hc⟩ := hs
    exact ⟨T,ht,hf,hg,fun P hp x hx hr => (hc P hp x hx hr).trans htn⟩
  have hb := order_budget h1 h2 alon aks hm (side a n)
  cases he : M n <;> rw [he] at hb
  · obtain ⟨i,hf⟩ := hb
    exact ⟨i,up hf⟩
  · obtain ⟨hk,hf⟩ := hb
    exact ⟨hk,up hf⟩
  · obtain ⟨Y,F,hf,hs⟩ := hb
    exact ⟨Y,F,hf,up hs⟩

theorem extended_joint (hp : FastPowerSums C) (hd : FastHankel C) (ha : 0 < a) :
    PowerGrowth (fun n => (extTotal C n (side a n):ℝ)) (rankOmega 1 a 1) ∧
    ∀ n d : ℕ, ∀ [NeZero n] [NeZero d], 2 ≤ n →
      let q := compareMin false univ (predict (r := n) (c := n) (d := d))
      n+1 ≤ 3^q ∧ q ≤ 2*bits n ∧
      Fits false univ (predict (r := n) (c := n) (d := d)) (extTotal C n d) (2*bits n) := by
  refine ⟨ext_total_rate C ha.le,?_⟩
  intro n d in' id' hn
  obtain ⟨hl,hu⟩ := extended_min hp hd hn d
  obtain ⟨T,ht,hf,hg,hc⟩ := (extended_upper hp hd n d).fits
  exact ⟨hl,hu,T,ht,hf,hg,fun P he x hx hr => (hc P he x hx hr).trans (bits_mul_self n)⟩

theorem crossover (ha : 0 < a) :
    2 < 1+a*(ω-1) ↔ 1/(ω-1) < a := by
  rw [div_lt_iff₀ (by linarith [two_le_omega] : 0 < ω-1)]
  constructor <;> intro h <;> linarith

theorem numerical_width (ha : 1/2 ≤ a) (hw : ω = 9/4)
    (he : rankOmega 1 a 1 = 2 + (2*a-1)^2/(4*a)) :
    1+a*(ω-1) = 1+5*a/4 ∧ (2 < 1+a*(ω-1) ↔ 4/5 < a) ∧
      rankOmega 1 a 1 - (1+a*(ω-1)) = (1-a^2)/(4*a) := by
  have h : 0 < a := by linarith
  rw [he,hw]
  refine ⟨by ring,by constructor <;> intro <;> linarith,?_⟩
  field_simp
  ring

end MatrixComplexity.BatchedTop1
