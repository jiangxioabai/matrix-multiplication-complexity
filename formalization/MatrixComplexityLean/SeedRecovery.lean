import MatrixComplexityLean.SeedLoss

/-! # Finite recovery estimates for one member of a jointly identifying family -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Real

/-- The two disjoint inner supports used to recover the mixed directions. -/
def SplitMeasurements (p d q l r : ℕ) :=
  ∃ (a b : ℕ) (X Y : Space ℝ (Fin p) (Fin q)),
    a ≤ l ∧ b ≤ l ∧ l ≤ a+b ∧ a ≤ Module.finrank ℝ X ∧ b ≤ Module.finrank ℝ Y ∧
    Projected (Fin (d/2)) X r ∧ Projected (Fin (d-d/2)) Y r

theorem SplitMeasurements.price (h : SplitMeasurements p d q l (4*m))
    (hp : 0 < p) (hd : 2 ≤ d) (hq : 0 < q) (hl : 0 < l) (hs : l ≤ p*q) :
    phi p d q l ≤ 18*m := by
  obtain ⟨a,b,X,Y,ha,hb,h0,hx,hy,h1,h2⟩ := h
  apply mixed_price hp hq hd hl hs ha hb h0
  · intro hu
    simpa using projected h1 (by simp; omega) hu hx
  · intro hv
    simpa using projected h2 (by simp; omega) hv hy

theorem phi_vector (hp : 1 ≤ x) (hq : 1 ≤ z) (hh : 1 ≤ y) (hs : y ≤ x*z) :
    phi x 1 z y ≤ y := by
  have h := log_le_log (zero_lt_one.trans_le hh) hs
  rw [log_mul (zero_lt_one.trans_le hp).ne' (zero_lt_one.trans_le hq).ne'] at h
  have he := omega_le_of_upper (weighted_entrywise
    (cut_pos (z:=log z) (log_nonneg hp) (log_nonneg hh)) (le_refl 0)
    (cut_pos (z:=log x) (log_nonneg hq) (log_nonneg hh)))
  rw [add_zero,cut_sum h] at he
  rw [phi,log_one]
  exact (exp_le_exp.mpr he).trans_eq (exp_log (zero_lt_one.trans_le hh))

theorem scale_four (hp : 1 ≤ x) (hd : 1 ≤ y) (hq : 1 ≤ z) {H : ℝ}
    (hh : 1 ≤ H) (hs : H ≤ x*z) (hl : 1 ≤ α) (he : H ≤ 4*α) :
    phi x y z H ≤ 4*phi x y z α := by
  have hr : 0 < phi x y z α := exp_pos _
  rcases le_total H α with h|h
  · exact (phi_mono hp hd hq hh h).trans (by linarith)
  · have hu := phi_block hp hd hq hl h hs (le_refl y)
    rw [div_self (zero_lt_one.trans_le hd).ne',mul_one,mul_comm] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (zero_lt_one.trans_le hl)).mpr he) hr.le)

theorem combine_recovery (hp : 0 < p) (hd : 0 < d) (hq : 0 < q)
    (hh : 0 < h) (hs : h ≤ p*q) (hm : h ≤ 3*m)
    (hrec : 2 ≤ d → ∃ l j : ℕ, l ≤ h ∧ h ≤ j+l ∧
      SplitMeasurements p d q l (4*m) ∧ RestrictedPair ℝ (Fin p) (Fin d) (Fin q) l l j (4*m)) :
    phi p d q (reduced p d q h) ≤ 72*m := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hs' : (h:ℝ) ≤ ↑p*↑q := by exact_mod_cast hs
  have hl' := reduced_one (x:=p) (z:=q) hd' hh'
  have hc := phi_mono hp' hd' hq' hl' reduced_le
  rcases (show d=1 ∨ 2≤d by omega) with he|he
  · subst d
    rw [Nat.cast_one] at hc ⊢
    have h3 : (h:ℝ) ≤ 3*m := by exact_mod_cast hm
    exact hc.trans ((phi_vector hp' hq' hh' hs').trans (by linarith))
  obtain ⟨l,j,hl,hj,h1,h2⟩ := hrec he
  rcases lt_or_ge (4*l:ℝ) (reduced p d q h) with ht|ht
  · exact hc.trans ((loss hp he hq hh hs ht hj h2).trans (by linarith))
  have hn : 0 < l := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at ht; linarith
  have hp0 := h1.price hp he hq hn (hl.trans hs)
  apply (scale_four hp' hd' hq' hl' (reduced_le.trans hs') (by exact_mod_cast hn) ht).trans
  linarith

def Allocation (p d q h m : ℕ) : Prop :=
  h ≤ p*q ∧ h ≤ 3*m ∧ (0 < h → phi p d q (reduced p d q h) ≤ 72*m)

end MatrixComplexity.LimitedRandomness
