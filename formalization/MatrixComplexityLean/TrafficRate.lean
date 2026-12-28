import MatrixComplexityLean.TrafficOptimum
import MatrixComplexityLean.TrafficSquare
import MatrixComplexityLean.TrafficFreeze

/-! # From finite phase inequalities to lower exponents -/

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

abbrev SizeRate (f : ℕ → ℕ) (x : ℝ) := PowerGrowth (fun n => (f n:ℝ)) x
abbrev Below (f : ℕ → ℕ) (x : ℝ) := LowerBound (fun n => (f n:ℝ)) x

/-- Arbitrary integer-valued capacities eventually between constant multiples
of the given power and large enough for a binary instruction. -/
structure Capacity (M : ℕ → ℕ) (μ : ℝ) : Prop where
  legal : ∀ᶠ n : ℕ in atTop, AdmissibleMemory (M n)
  upper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (M n:ℝ) ≤ C*(n:ℝ)^μ
  lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, (n:ℝ)^μ ≤ c*(M n:ℝ)

theorem Capacity.rate (h : Capacity M μ) : SizeRate M μ := by
  obtain ⟨c,hc,he⟩ := h.lower
  obtain ⟨C,hC,hg⟩ := h.upper
  exact ⟨(MemoryRecomputationAttention.admissible_of_power_le μ
    (Eventually.of_forall fun n => le_refl ((n:ℝ)^μ))).scale hC |>.reduce hg,
    lowerBound_of_scaled_bound hc he⟩

theorem Capacity.pos (h : Capacity M μ) : ∀ᶠ n : ℕ in atTop, 0 < M n :=
  h.legal.mono fun _ hn => Nat.lt_of_lt_of_le (by decide : 0 < 2) hn

def Fits (M T : ℕ → ℕ) := ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (M n:ℝ) ≤ C*T n

theorem Capacity.fits (h : Capacity M μ) (hμ : μ ≤ x)
    (ht : ∀ᶠ n : ℕ in atTop, (n:ℝ)^x ≤ T n) : Fits M T := by
  obtain ⟨C,hC,hg⟩ := h.upper
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hg,ht] with n hn hm ht
  exact hm.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) hμ).trans ht) hC.le)

theorem scaled_size (c : ℕ) (hc : 0 < c) (h : SizeRate F x) : SizeRate (fun n => c*F n) x := by
  simpa [SizeRate] using h.scale (show 0 < (c:ℝ) by exact_mod_cast hc)

theorem wire_growth (r : Arms) (t : ℝ) (h : SizeRate F x) :
    PowerGrowth (fun n => wireCost r (F n) t) (x*(t/r.scale)) := h.rpow _

theorem charge_rate (spec : SpectralPlacement) (hm : Capacity M μ) (ht : Fits M T)
    (hg : SizeRate G γ) (hu : SizeRate U x) (hv : SizeRate V y) (hw : SizeRate W z)
    (ha : SizeRate A α) (hb : SizeRate B β) (hc : SizeRate C α')
    (h : ∀ᶠ n : ℕ in atTop, ∃ p, p*M n ≤ T n + M n ∧
      Cover (A n) (B n) (C n) (bundle ℝ (G n) (U n) (V n) (W n)) p) (r : Arms) :
    Below T (μ + (γ + (x*((r.x+r.z)/r.scale) +
      (y*((r.x+r.y)/r.scale) + z*((r.y+r.z)/r.scale)))) -
      (α*(r.x/r.scale) + (β*(r.y/r.scale) + α'*(r.z/r.scale)))) := by
  obtain ⟨D,hD,hT⟩ := ht
  have top := hm.rate.mul (hg.mul ((wire_growth r (r.x+r.z) hu).mul
    ((wire_growth r (r.x+r.y) hv).mul (wire_growth r (r.y+r.z) hw))))
  have bot := (wire_growth r r.x ha).mul ((wire_growth r r.y hb).mul (wire_growth r r.z hc))
  apply (top.div bot).lower.transfer (show (0:ℝ) < 1+D by linarith)
  filter_upwards [bot.pos,hT,h] with n hh he hh'
  obtain ⟨p,hp,h⟩ := hh'
  have hi : (M n:ℝ)*p ≤ (1+D)*T n := by
    have hb : (p:ℝ)*M n ≤ T n + (M n:ℝ) := by exact_mod_cast hp
    linarith
  rw [div_le_iff₀ hh]
  exact (mul_le_mul_of_nonneg_left (tripod spec h r) (Nat.cast_nonneg _)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hi hh.le)

end MatrixComplexity.Communication
