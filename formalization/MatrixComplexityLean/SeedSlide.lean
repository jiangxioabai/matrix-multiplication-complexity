import MatrixComplexityLean.SeedDisk

/-! # A rational inward step tangent to the sphere at first order -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

namespace Link

variable {R b c t : ℝ} {x y z g : I → ℝ}

def crit {K : Type} [Field K] (R : K) (x g : I → K) : Prop :=
  ∀ i, R * g i = dp x g * x i

def dir (R : ℝ) (x g : I → ℝ) := dp x g • x - R • g

theorem dir_eq : dir R x g = 0 ↔ crit R x g := by
  rw [dir,sub_eq_zero,eq_comm,funext_iff]
  rfl

theorem face (hR : 0 < R) (hx : x ∈ disk I R) (h : ¬ crit R x g) :
    dp g (dir R x g) < 0 := by
  have hp := strict (mt dir_eq.mp h)
  have hd : dp x x ≤ R := hx
  have he : dp (dir R x g) (dir R x g) + R * dp g (dir R x g) =
      dp x g ^ 2 * (dp x x - R) := by
    unfold dir
    simp only [dp_sub,dp_diff,dp_scale,dp_scalar,dp_comm g x]
    ring
  apply lt_of_mul_lt_mul_left _ hR.le
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (dp x g)) (sub_nonpos.mpr hd)]

def speed (R b : ℝ) (x g : I → ℝ) := b ^ 2 • dir R x g

def slip (R t : ℝ) (x v : I → ℝ) :=
  (1 + t^2 * dp v v / R)⁻¹ • (x + t • v)

theorem inside (hR : 0 < R) (hx : x ∈ disk I R)
    (ht : -2 * t * b^2 * dp x g ≤ 1) : slip R t x (speed R b x g) ∈ disk I R := by
  let v := speed R b x g
  let r := dp x x
  let s := t^2 * dp v v
  have hr : r ≤ R := hx
  have hs : 0 ≤ s := mul_nonneg (sq_nonneg _) (pos _)
  have hv : dp x v = b^2 * dp x g * (r-R) := by
    unfold v speed dir r
    rw [dp_scalar,dp_diff,dp_scalar,dp_scalar]
    ring
  have he : dp (x+t • v) (x+t • v) ≤ R + s := by
    rw [dp_add,dp_plus,dp_plus,dp_scalar,dp_scale,dp_scale,dp_scalar,dp_comm v x,hv]
    change r + _ + _ ≤ R + t^2 * dp v v
    linarith [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hr)]
  let d := 1 + t^2 * dp v v / R
  have hd : 1 ≤ d := le_add_of_nonneg_right (div_nonneg hs hR.le)
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have h1 : R+s=R*d := by unfold d s; field_simp
  change dp (d⁻¹ • (x+t • v)) (d⁻¹ • (x+t • v)) ≤ R
  rw [dp_scale,dp_scalar,inv_mul_le_iff₀ hd',inv_mul_le_iff₀ hd']
  rw [h1,mul_comm R] at he
  exact he.trans (le_mul_of_one_le_left (by positivity) hd)

theorem slip_eq (R t : ℝ) (x v : I → ℝ) (h : 0 < R) :
    slip R t x v = x + t •
      ((1+t^2*dp v v/R)⁻¹ • (v-(t*dp v v/R) • x)) := by
  have he : 0 < 1+t^2*dp v v/R :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg (sq_nonneg _) (pos _)) h.le)
  funext i
  simp only [slip,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  have hp : 0 < R + t^2*dp v v := add_pos_of_pos_of_nonneg h (mul_nonneg (sq_nonneg _) (pos _))
  field_simp [hp.ne']
  ring

end Link

end MatrixComplexity.LimitedRandomness
