import MatrixComplexityLean.TrafficRate

/-! # Exact lower rates for products and the score span -/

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

theorem one_rate : SizeRate (fun _ => 1) 0 := by
  simpa [SizeRate] using PowerGrowth.const (show (0:ℝ)<1 by norm_num)

theorem natural_rate : SizeRate id 1 := PowerGrowth.nat

theorem mm_large_lower (h : ∀ᶠ n in atTop, ComputesIO (mm n (side α n) n (M n)) (T n)) :
    Below T 2 := by
  apply lowerBound_of_scaled_bound (show (0:ℝ)<1 by norm_num)
  filter_upwards [h] with n hn
  rw [one_mul,Real.rpow_two,sq]
  exact_mod_cast mm_writes hn

theorem mm_lower_rate (spec : SpectralPlacement) (H : SortedFormula)
    (ha : 0 < α) (ha' : α ≤ 1) (hμ : μ ≤ 2*α) (hm : Capacity M μ)
    (h : ∀ᶠ n in atTop, ComputesIO (mm n (side α n) n (M n)) (T n)) :
    Below T (μ + rankOmega (1-μ/2) (α-μ/2) (1-μ/2)) := by
  have ht : Fits M T := by
    apply hm.fits (x:=2) (by linarith)
    filter_upwards [h] with n hn
    rw [Real.rpow_two,sq]
    exact_mod_cast mm_writes hn
  have hs := scaled_size 2 (by decide) hm.rate
  apply optimize H (by linarith) (by linarith)
  intro t hτ
  have he := charge_rate spec hm ht one_rate natural_rate (side_growth ha.le) natural_rate
    hs hs hs ((hm.pos.and h).mono fun n hn => mm_cover isOpen_univ univ_nonempty hn.1 hn.2)
    (slopeArms hτ)
  rw [slope_value] at he
  simp only [slopeArms,id_eq] at he
  convert he using 1
  unfold curved
  have h2 : 0 < 2-t := by linarith [hτ.2]
  field_simp
  <;> ring

def Attain (α : ℝ) (M T : ℕ → ℕ) :=
  ∀ᶠ n in atTop, ComputesIO (attention n (side α n) (M n)) (T n)

theorem Attain.size (h : Attain α M T) : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1+α) ≤ T n := by
  filter_upwards [h,eventually_ge_atTop 2] with n hn h2
  rw [Real.rpow_add (by positivity : 0 < (n:ℝ)),Real.rpow_one]
  refine (mul_le_mul_of_nonneg_left (side_ge α n) (Nat.cast_nonneg n)).trans ?_
  have hh := attention_reads h2 hn
  exact_mod_cast (show n*side α n ≤ T n by nlinarith)

theorem Attain.input (h : Attain α M T) : Below T (1+α) := by
  apply lowerBound_of_scaled_bound (show (0:ℝ)<1 by norm_num)
  simpa using h.size

theorem predecessor_rate : SizeRate (fun n => n-1) 1 := by
  refine ⟨natural_rate.upper.reduce ?_,natural_rate.lower.transfer (show (0:ℝ)<2 by norm_num) ?_⟩
  · exact Eventually.of_forall fun n => Nat.cast_le.mpr (Nat.sub_le _ _)
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact_mod_cast (show n ≤ 2*(n-1) by omega)

theorem span_rate (spec : SpectralPlacement) (H : SortedFormula)
    (ha : 0 < α) (hμ : μ ≤ 1) (hm : Capacity M μ) (h : Attain α M T) :
    Below T (μ + rankOmega (1-μ) α (1-μ)) := by
  have ht := hm.fits (x:=1+α) (by linarith) h.size
  have hs := scaled_size 2 (by decide) hm.rate
  have hc : SizeRate (fun n => 2*M n * (2*M n)) (μ+μ) := by
    simpa [SizeRate] using hs.mul hs
  apply optimize H (by linarith) ha.le
  intro t hτ
  have he := charge_rate spec hm ht one_rate natural_rate (side_growth ha.le) predecessor_rate
    hs hs hc (by
      filter_upwards [hm.pos,h,eventually_ge_atTop 1] with n hn hh h1
      cases n with
      | zero => omega
      | succ n => exact internal_cover hn hh) (slopeArms hτ)
  rw [slope_value] at he
  simp only [slopeArms,id_eq] at he
  convert he using 1
  unfold curved
  have h2 : 0 < 2-t := by linarith [hτ.2]
  field_simp
  <;> ring

end MatrixComplexity.Communication
