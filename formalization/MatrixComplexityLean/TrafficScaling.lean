import MatrixComplexityLean.TrafficRegions
import MatrixComplexityLean.TrafficReadout

/-! # Choosing blocks when the capacity has arbitrary constant factors -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

open AsymptoticCosts DeltaRule
open MemoryRecomputationAttention (SortedFormula)
variable {x y z α' β γ τ : ℝ} {F G U V W A B C L M T P : ℕ → ℕ}

def width (x : ℝ) (c n : ℕ) := side x n / c
def groups (x : ℝ) (c n : ℕ) := (2*c)*side x n

theorem side_bound (hx : 0 ≤ x) (hn : 1 ≤ n) : (side x n:ℝ) ≤ 2*(n:ℝ)^x := by
  have h := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg n) x)
  unfold side
  linarith [Real.one_le_rpow (Nat.one_le_cast.mpr hn) hx]

theorem width_upper (hx : 0 ≤ x) (c : ℕ) : NatUpper (width x c) x :=
  NatUpper.reduce (f:=side x) (side_growth hx).upper
    (Eventually.of_forall fun n => Nat.div_le_self _ _)

theorem groups_upper (hx : 0 ≤ x) (c : ℕ) : NatUpper (groups x c) x :=
  NatUpper.scale _ (f:=side x) (side_growth hx).upper

theorem width_pos (hx : 0 < x) {c : ℕ} (hc : 0 < c) : ∀ᶠ n in atTop, 0 < width x c n := by
  filter_upwards [(tendsto_natCast_atTop_iff.mp
    ((side_growth hx.le).tendsto hx)).eventually_ge_atTop c] with n h
  exact Nat.div_pos h hc

theorem group_fit (hy : y ≤ x) {c : ℕ} (hc : 0 < c) (hn : 1 ≤ n)
    (hh : 0 < width y c n) :
    side x n ≤ groups (x-y) c n * width y c n := by
  have hu : side y n ≤ 2*c*width y c n := by
    unfold width at *
    have he := Nat.mod_add_div (side y n) c
    have ht := Nat.mod_lt (side y n) hc
    nlinarith [Nat.mul_le_mul_left c hh]
  have he : side x n ≤ side (x-y) n * side y n := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul,show (n:ℝ)^x = (n:ℝ)^(x-y)*(n:ℝ)^y by
      rw [← Real.rpow_add (by positivity),sub_add_cancel]]
    exact mul_le_mul (side_ge _ _) (side_ge _ _) (by positivity) (by positivity)
  exact he.trans ((Nat.mul_le_mul_left _ hu).trans (le_of_eq (by unfold groups;ring)))

theorem group_fit_n (hy : y ≤ 1) {c : ℕ} (hc : 0 < c) (hn : 1 ≤ n)
    (hh : 0 < width y c n) : n ≤ groups (1-y) c n * width y c n := by
  simpa only [side,Real.rpow_one,Nat.ceil_natCast] using group_fit hy hc hn hh

/-- A single constant in the choice of block size handles arbitrary
multiplicative slack in the memory sequence. -/
theorem capacity_slice (hm : Capacity M μ) (hy : 0 < y) (hz : 0 ≤ z) (h : y+z ≤ μ) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ n in atTop,
      0 < width y c n ∧ 6 * width y c n * side z n + 4 ≤ M n := by
  obtain ⟨D,hD,he⟩ := hm.lower
  obtain ⟨c,hc⟩ := exists_nat_gt (48*D)
  have hc' : 0 < c := by exact_mod_cast (show (0:ℝ) < c by linarith)
  have hm' := hm.rate.tendsto (by linarith : 0 < μ)
  refine ⟨c,hc',?_⟩
  filter_upwards [he,hm'.eventually_ge_atTop 8,width_pos hy hc',eventually_ge_atTop 1]
    with n hn h8 hw h1
  refine ⟨hw,?_⟩
  have hi : (c:ℝ) * width y c n ≤ (side y n:ℝ) := by
    exact_mod_cast Nat.mul_div_le (side y n) c
  have hb : (c:ℝ) * width y c n * side z n ≤ 4 * (D*M n) := by
    calc
      _ ≤ 2*(n:ℝ)^y * (2*(n:ℝ)^z) :=
        mul_le_mul (hi.trans (side_bound hy.le h1)) (side_bound hz h1) (by positivity) (by positivity)
      _ = 4 * (n:ℝ)^(y+z) := by rw [Real.rpow_add (by positivity)];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr h1) h).trans hn) (by norm_num)
  have hw' : 6 * (width y c n:ℝ) * side z n + 4 ≤ M n := by
    apply le_of_mul_le_mul_left _ hD
    nlinarith [mul_le_mul_of_nonneg_right hc.le
      (show 0 ≤ (width y c n:ℝ) * side z n by positivity)]
  exact_mod_cast hw'

end MatrixComplexity.Communication
