import MatrixComplexityLean.SeedCap

/-! # Switching between mixed measurements and the output Hessian -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Real
variable {H L : ℝ}

theorem survive_quarter (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) (hh : 0 < h)
    (hl : 4*(l:ℝ) < reduced p d q h) (hj : h ≤ j+l)
    (h1 : j ≤ 2*v + b*b) (h2 : j ≤ v+b*q) (h3 : j ≤ v+b*p)
    (hb : b*d ≤ 2*l) : h ≤ 4*v := by
  have hs := lt_min_iff.mp hl
  have h4 : 4*l < h := by exact_mod_cast hs.1
  rcases lt_max_iff.mp hs.2 with ht|ht
  · have hc : (b:ℝ)*d ≤ 2*l := by exact_mod_cast hb
    have h5 : (2:ℝ)*b < √(↑h : ℝ) := by
      apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α:=ℝ) d)
      nlinarith
    have he : 4*(b*b)<h := by
      have h0 : (4:ℝ)*(b*b:ℝ)<h := by
        nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) h),Nat.cast_nonneg (α:=ℝ) b,
          sqrt_nonneg (h:ℝ)]
      exact_mod_cast h0
    omega
  · have h0 := (lt_div_iff₀ (by positivity)).mp ht
    have he : 4*l * min p q < d*h := by exact_mod_cast h0
    have hmin : 2*b * min p q < h := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le d)
      nlinarith [Nat.mul_le_mul_right (2*min p q) hb]
    rcases le_total p q with h|h
    · rw [min_eq_left h] at hmin
      rw [mul_assoc] at hmin
      omega
    · rw [min_eq_right h] at hmin
      rw [mul_assoc] at hmin
      omega

theorem quarter_bound (hp : 1 ≤ x) (hd : 1 ≤ y) (hq : 1 ≤ z) (hh : 1 ≤ H)
    (hs : H ≤ x*z) (hl : 1 ≤ L) (hb : H ≤ 4*L) (hu : 1 ≤ α) (hy : α ≤ y)
    (hy' : y ≤ 2*α) :
    phi x y z H ≤ 8*phi x α z L := by
  have hpos : 0 < phi x α z L := exp_pos _
  have hv := zero_lt_one.trans_le hu
  have hw := zero_lt_one.trans_le hd
  rcases le_total H L with he|he
  · have ht := phi_block hp hu hq hh le_rfl hs hy
    rw [div_self (zero_lt_one.trans_le hh).ne',mul_one] at ht
    have h1 := phi_mono hp hu hq hh he
    have h2 : y/α ≤ 2 := (div_le_iff₀ hv).mpr hy'
    exact ht.trans ((mul_le_mul h1 h2 (by positivity) hpos.le).trans (by linarith))
  · have ht := phi_block hp hu hq hl he hs hy
    have h1 : H/L ≤ 4 := (div_le_iff₀ (zero_lt_one.trans_le hl)).mpr hb
    have h2 : y/α ≤ 2 := (div_le_iff₀ hv).mpr hy'
    have h3 := zero_lt_one.trans_le hh
    have h4 := zero_lt_one.trans_le hl
    exact ht.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h1 hpos.le)
      h2 (by positivity) (by positivity)).trans_eq (by ring))

theorem loss (hp : 0 < p) (hd : 2 ≤ d) (hq : 0 < q) (hh : 0 < h)
    (hs : h ≤ p*q) (hl : 4*(l:ℝ) < reduced p d q h) (hj : h ≤ j+l)
    (hb : RestrictedPair ℝ (Fin p) (Fin d) (Fin q) l l j (4*m)) :
    phi p d q h ≤ 32*m := by
  let u := d-d/2
  have hu : 0 < u := by unfold u; omega
  have hu' : u ≤ d := by unfold u; omega
  have he : d ≤ 2*u := by unfold u; omega
  obtain ⟨v,h1,h2,h3,hv⟩ := hb.survivors (by simpa [size] using hp)
    (by simpa [size] using hq) hu (by simpa [size] using hu')
  simp only [size,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at h1 h2 h3 hv
  have h0 : l/(d-u+1)*d ≤ 2*l := by
    have h4 := Nat.div_mul_le_self l (d-u+1)
    nlinarith [Nat.mul_le_mul_left (l/(d-u+1)) (show d ≤ 2*(d-u+1) by unfold u; omega)]
  have hq' := survive_quarter hp (by omega) hq hh hl hj h1 h2 h3 h0
  have hv' : 0 < v := by omega
  refine (quarter_bound (x:=p) (y:=d) (z:=q) (H:=h) (L:=v) (α:=u)
    (by exact_mod_cast hp) (by exact_mod_cast (show 1≤d by omega)) (by exact_mod_cast hq)
    (by exact_mod_cast hh) (by exact_mod_cast hs) (by exact_mod_cast hv')
    (by exact_mod_cast hq') (by exact_mod_cast hu) (by exact_mod_cast hu') (by exact_mod_cast he)).trans ?_
  linarith [hv hv']

end MatrixComplexity.LimitedRandomness
