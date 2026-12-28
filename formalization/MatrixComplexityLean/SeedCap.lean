import MatrixComplexityLean.SeedPair

/-! # The reduced area and the cost of a shorter inner dimension -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Real
variable {H L u' : ℝ}

/-- Written as a monotone combination so no division by a vanishing square
root is needed at the origin. -/
def reduced (p d q H : ℝ) := min H (max (d*√H) (d*H/min p q))

theorem reduced_mono (hp : 0 ≤ x) (hd : 0 ≤ y) (hq : 0 ≤ z) (h : H ≤ L) :
    reduced x y z H ≤ reduced x y z L := by unfold reduced; gcongr

theorem reduced_eq (hp : 1 ≤ x) (hd : 1 ≤ y) (hq : 1 ≤ z) (hh : 1 ≤ H)
    (h : H ≤ y^2 ∨ min x z ≤ y) : reduced x y z H = H := by
  unfold reduced
  apply min_eq_left
  rcases h with h|h
  · apply le_max_of_le_left
    have h0 := zero_le_one.trans hh
    have h1 := (sqrt_le_iff.mpr ⟨zero_le_one.trans hd,h⟩)
    nlinarith [sq_sqrt h0,Real.sqrt_nonneg H]
  · apply le_max_of_le_right
    exact (le_div_iff₀ (zero_lt_one.trans_le (le_min hp hq))).mpr
      (by nlinarith)

theorem reduced_one (hd : 1 ≤ y) (hh : 1 ≤ H) : 1 ≤ reduced x y z H :=
  le_min hh (le_max_of_le_left (one_le_mul_of_one_le_of_one_le hd (one_le_sqrt.mpr hh)))

theorem reduced_le : reduced x y z H ≤ H := min_le_left _ _

theorem phi_ratio (hp : 1 ≤ x) (hd : 1 ≤ y) (hq : 1 ≤ z) (hh : 1 ≤ H)
    (h : H ≤ x*z) (hl : 1 ≤ L) (hlt : L ≤ H) (hu : 1 ≤ u') (hu' : u' ≤ y) :
    phi x y z H * L * u' ≤ phi x u' z L * H * y := by
  have he := phi_block hp hu hq hl hlt h hu'
  have hp' := zero_lt_one.trans_le hl
  have hd' := zero_lt_one.trans_le hu
  field_simp at he
  linarith

theorem shorter_price (hp : 1 ≤ x) (hd : 1 ≤ y) (hq : 1 ≤ z) (hh : 1 ≤ H)
    (h : H ≤ x*z) (hl : 0 ≤ L) (hlt : L ≤ H) (hu : 1 ≤ u') (hu' : u' ≤ y)
    (h0 : L = 0 ∨ 1 ≤ L) (hr : 0 ≤ α) (hs : 0 < L → phi x u' z L ≤ α) :
    phi x y z H * L * u' ≤ α * H * y := by
  rcases h0 with h0|h0
  · rw [h0,mul_zero,zero_mul]
    have hp' := zero_lt_one.trans_le hh
    have hd' := zero_lt_one.trans_le hd
    positivity
  apply (phi_ratio hp hd hq hh h h0 hlt hu hu').trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hs (zero_lt_one.trans_le h0)) (zero_le_one.trans hh))
    (zero_le_one.trans hd)

theorem half_product (hd : 2 ≤ d) :
    (9:ℝ)*↑(d/2:ℕ)*↑(d-d/2:ℕ) ≥ 2*(d:ℝ)^2 := by
  have hv : ((d-d/2:ℕ):ℝ) = (d:ℝ) - ↑(d/2:ℕ) := Nat.cast_sub (by omega)
  have h1 : (2:ℝ)*↑(d/2:ℕ) ≤ d := by exact_mod_cast (show 2*(d/2) ≤ d by omega)
  have h2 : (d:ℝ) ≤ 2*↑(d/2:ℕ)+1 := by exact_mod_cast (show d ≤ 2*(d/2)+1 by omega)
  rw [hv]
  rcases (show d = 2 ∨ 3 ≤ d by omega) with h|h
  · subst d; norm_num
  have h3 : (3:ℝ) ≤ d := by exact_mod_cast h
  nlinarith [sq_nonneg ((d:ℝ)-2*↑(d/2:ℕ))]

theorem mixed_price (hp : 0 < p) (hq : 0 < q) (hd : 2 ≤ d) (hl : 0 < l) (hs : l ≤ p*q)
    (ha : a ≤ l) (hb : b ≤ l) (hab : l ≤ a+b)
    (hr : 0 < a → phi p (d/2:ℕ) q a ≤ 4*m) (ht : 0 < b → phi p (d-d/2:ℕ) q b ≤ 4*m) :
    phi p d q l ≤ 18*m := by
  let A : ℝ := ↑(d/2:ℕ)
  let B : ℝ := ↑(d-d/2:ℕ)
  have h0 (t : ℕ) : (t:ℝ)=0 ∨ 1 ≤ (t:ℝ) := by exact_mod_cast (show t=0 ∨ 1≤t by omega)
  have ha' : 1 ≤ A := by unfold A; exact_mod_cast (show 1≤d/2 by omega)
  have hb' : 1 ≤ B := by unfold B; exact_mod_cast (show 1≤d-d/2 by omega)
  have hc : A+B = d := by unfold A B; exact_mod_cast (show d/2+(d-d/2)=d by omega)
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1≤d by omega)
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have h1 := shorter_price (H:=l) hp' hd' hq' hl' (by exact_mod_cast hs)
    (Nat.cast_nonneg a) (by exact_mod_cast ha) ha' (by linarith) (h0 _)
    (by positivity : (0:ℝ) ≤ 4*m) (fun h => hr (Nat.cast_pos.mp h))
  have h2 := shorter_price (H:=l) hp' hd' hq' hl' (by exact_mod_cast hs)
    (Nat.cast_nonneg b) (by exact_mod_cast hb) hb' (by linarith) (h0 _)
    (by positivity : (0:ℝ) ≤ 4*m) (fun h => ht (Nat.cast_pos.mp h))
  have h3 : (l:ℝ) ≤ ↑a+↑b := by exact_mod_cast hab
  have h4 : 2*(d:ℝ)^2 ≤ 9*A*B := half_product hd
  have hn : 0 < phi p d q l := Real.exp_pos _
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<2*l*d^2 by positivity)
  have A0 := zero_lt_one.trans_le ha'
  have B0 := zero_lt_one.trans_le hb'
  linear_combination
    9*B*h1 + 9*A*h2 + 9*phi p d q l*A*B*h3 + phi p d q l*l*h4 + 36*m*l*d*hc

end MatrixComplexity.LimitedRandomness
