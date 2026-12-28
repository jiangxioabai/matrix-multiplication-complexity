import MatrixComplexityLean.TrafficExponent

/-! # Independent products and the lower envelope -/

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

theorem size_div (hf : SizeRate F x) (hg : SizeRate G y)
    (he : ∀ᶠ n in atTop, G n ≤ F n) : SizeRate (fun n => F n / G n) (x-y) := by
  have h := hf.div hg
  refine ⟨h.upper.reduce (Eventually.of_forall fun _ => Nat.cast_div_le),
    h.lower.transfer (show (0:ℝ) < 2 by norm_num) ?_⟩
  filter_upwards [he,hg.pos] with n hn hh
  have hp : 0 < G n := by exact_mod_cast hh
  have hu : F n < (F n / G n + 1)*G n := by
    rw [Nat.add_mul,one_mul]
    nlinarith [Nat.mod_add_div (F n) (G n),Nat.mod_lt (F n) hp]
  have he : 0 < F n / G n := Nat.div_pos hn hp
  rw [div_le_iff₀ hh]
  exact_mod_cast hu.le.trans (Nat.mul_le_mul_right (G n) (show F n/G n+1 ≤ 2*(F n/G n) by omega))

theorem side_small (hα : α ≤ 1) (hn : 1 ≤ n) : side α n ≤ n := by
  apply Nat.ceil_le.mpr
  exact (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) hα).trans_eq (Real.rpow_one _)

theorem independent_rate (spec : SpectralPlacement) (ha : 0 < α) (ha' : α ≤ 1)
    (hμ : μ ≤ 2*α) (hm : Capacity M μ) (h : Attain α M T) :
    Below T (1+5*α/4-μ/8) := by
  have ht := hm.fits (x:=1+α) (by linarith) h.size
  have hg := size_div natural_rate (side_growth ha.le)
    ((eventually_ge_atTop 1).mono fun n hn => side_small ha' hn)
  have h4 : SizeRate (fun _ => 4) 0 := by
    simpa [SizeRate] using PowerGrowth.const (show (0:ℝ)<4 by norm_num)
  have hs := size_div (side_growth ha.le) h4 ((tendsto_natCast_atTop_iff.mp
    ((side_growth ha.le).tendsto ha)).eventually_ge_atTop 4)
  have hl := scaled_size 4 (by decide) hm.rate
  have he := charge_rate spec hm ht hg hs hs hs hl hl hl (by
    filter_upwards [hm.pos,h,eventually_ge_atTop 1] with n hn hh h1
    haveI : NeZero n := ⟨by omega⟩
    have hn' := side_pos α h1
    apply independent_cover hn _ _ hh
    · exact (Nat.mul_le_mul_left (n / side α n) (show 4*(side α n/4) ≤ side α n by omega)).trans
        (Nat.div_mul_le_self n (side α n))
    · omega) equalArms
  convert he using 1
  norm_num [Arms.scale,equalArms]
  <;> ring

def scores (a μ : ℝ) := μ + rankOmega (1-μ) a (1-μ)
def batches (a μ : ℝ) := 1 + 5*a/4 - μ/8
def lower (a μ : ℝ) := max (1+a)
  (max (if μ ≤ 2*a then batches a μ else 1+a) (if μ ≤ 1 then scores a μ else 1+a))

def tiled (a μ : ℝ) := μ+rankOmega (1-μ/2) (a-μ/2) (1-μ/2)
def upper (a μ : ℝ) := if μ ≤ 2*a then tiled a μ else 2+2*a-μ
def mmRate (a μ : ℝ) := if μ ≤ 2*a then tiled a μ else 2

theorem below_max (h : Below T x) (g : Below T y) : Below T (max x y) := by
  rcases le_total x y with a|a
  · rwa [max_eq_right a]
  · rwa [max_eq_left a]

theorem attention_lower (spec : SpectralPlacement) (H : SortedFormula)
    (ha : 0 < α) (ha' : α ≤ 1) (hm : Capacity M μ) (h : Attain α M T) :
    Below T (lower α μ) := by
  refine below_max h.input (below_max ?_ ?_)
  · split
    · exact independent_rate spec ha ha' (by assumption) hm h
    · exact h.input
  · split
    · exact span_rate spec H ha (by assumption) hm h
    · exact h.input

end MatrixComplexity.Communication
