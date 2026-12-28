import MatrixComplexityLean.TopWidths

/-! # Minimum comparison counts uniformly over the requested list length -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


open AsymptoticCosts DeltaRule

inductive Mode
  | first
  | ordered (k : ℕ)
  | unordered (k : ℕ)

def Mode.Valid (n : ℕ) : Mode → Prop
  | .first => 0 < n
  | .ordered k => 0 < k ∧ k ≤ n
  | .unordered k => 0 < k ∧ k < n

def attainable (n d : ℕ) (mode : Mode) (rat : Bool) (s c : ℕ) : Prop :=
  match mode with
  | .first => ∃ _ : NeZero n, Fits rat univ (predict (r := n) (c := n) (d := d)) s c
  | .ordered k => ∃ hk : k ≤ n, Fits rat univ (ordering (r := n) (d := d) hk) s c
  | .unordered k => ∃ Y : Type, ∃ F : Data (Batch n n d) → Data Y,
      Unordered F k ∧ Fits rat univ F s c

def queries (n d : ℕ) (M : Mode) :=
  sInf {c : ℕ | ∃ s, attainable n d M true s c}

variable {n d C R s c : ℕ} {a : ℝ} {M : Mode}

theorem order_budget (h1 : FastProductTree C) (h2 : FastBinaryConvolution C)
    (alon : AlonSignConditions) (aks : AKS R) (h : M.Valid n) (d : ℕ) :
    attainable n d M true (sortTotal C R n d) (sortingTests R n d) := by
  cases M with
  | first =>
    letI : NeZero n := ⟨Nat.ne_of_gt h⟩
    exact ⟨inferInstance,(rational_upper h1 h2 alon aks n d).fits⟩
  | ordered k => exact ⟨h.2,(ordered_upper h1 h2 alon aks h.2 d).fits⟩
  | unordered k =>
    exact ⟨_,_,ordering_unordered n d h.2.le,(ordered_upper h1 h2 alon aks h.2.le d).fits⟩

theorem order_lower (h : M.Valid n) (hd : 32 ≤ d) (hn : d ≤ n)
    (hc : attainable n d M true s c) :
    n*d ≤ 512*c ∧ charge n d ≤ factor*2*s := by
  cases M with
  | first =>
    obtain ⟨i,hi⟩ := hc
    exact rational_tests (task_predict ..) hi hd hn
  | ordered k =>
    obtain ⟨hk,hi⟩ := hc
    exact rational_tests (task_ordered d hk h.1) hi hd hn
  | unordered k =>
    obtain ⟨Y,F,hf,hi⟩ := hc
    exact rational_tests (task_unordered hf h.1 h.2) hi hd hn

theorem uniform_comparisons (h1 : FastProductTree C) (h2 : FastBinaryConvolution C)
    (alon : AlonSignConditions) (aks : AKS R) (h : M.Valid n) (hd : 32 ≤ d) (hn : d ≤ n) :
    n*d ≤ 512*queries n d M ∧ queries n d M ≤ sortingTests R n d ∧
      sortingTests R n d ≤ 35*R*(n*d)*bits n^2 := by
  have hc := order_budget h1 h2 alon aks h d
  let S := {c : ℕ | ∃ s, attainable n d M true s c}
  have he : sInf S ∈ S := csInf_mem ⟨_,_,hc⟩
  obtain ⟨s,hs⟩ := he
  exact ⟨(order_lower h hd hn hs).1,csInf_le (OrderBot.bddBelow S) ⟨_,hc⟩,
    tests_explicit (by omega) (by omega) R⟩

theorem comparison_exponent (h1 : FastProductTree C) (h2 : FastBinaryConvolution C)
    (alon : AlonSignConditions) (aks : AKS R) (ha : 0 < a) (hu : a ≤ 1)
    (M : ℕ → Mode) (h : ∀ᶠ n in atTop, (M n).Valid n) :
    PowerGrowth (fun n => (queries n (side a n) (M n):ℝ)) (1+a) := by
  refine ⟨NatUpper.reduce (test_rate R ha.le) ?_,
    (PowerGrowth.nat.mul (side_growth ha.le)).lower.transfer (by norm_num : (0:ℝ)<512) ?_⟩
  · filter_upwards [h,widths ha hu] with n h' ht
    exact (uniform_comparisons h1 h2 alon aks h' ht.1 ht.2).2.1
  filter_upwards [h,widths ha hu] with n h' ht
  exact_mod_cast (uniform_comparisons h1 h2 alon aks h' ht.1 ht.2).1

end MatrixComplexity.BatchedTop1
