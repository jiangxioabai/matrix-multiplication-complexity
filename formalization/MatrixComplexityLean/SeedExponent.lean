import MatrixComplexityLean.SeedPowers

/-! # Subadditivity and positive homogeneity of the symbolic exponent -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Real DeltaRule.RectangularRankPowerProgram
variable {x' y' z' t g : ℝ}

theorem exact_rect (p d q : ℕ) : Terms (rectangularCoefficients (I:=Fin p) (J:=Fin d)
    (K:=Fin q)) (rectRank p d q) := by
  obtain ⟨R⟩ := rectRank_spec p d q
  exact ⟨R.left,R.right,R.output,R.computes⟩

def splitPairs {p d u v : ℕ} (t : Fin (p*u) × Fin (d*v)) :
    (Fin p × Fin d) × (Fin u × Fin v) :=
  weave (finProdFinEquiv.symm t.1,finProdFinEquiv.symm t.2)

theorem rank_tensor :
    rectRank (p*u) (d*v) (q*w) ≤ rectRank p d q * rectRank u v w := by
  have h := ((exact_rect p d q).boxed (exact_rect u v w)).pull splitPairs splitPairs splitPairs
  have he : (fun (i : Fin (p*u) × Fin (d*v)) (j : Fin (d*v) × Fin (q*w))
      (k : Fin (p*u) × Fin (q*w)) =>
      box (rectangularCoefficients (I:=Fin p) (J:=Fin d) (K:=Fin q))
        (rectangularCoefficients (I:=Fin u) (J:=Fin v) (K:=Fin w))
        (splitPairs i) (splitPairs j) (splitPairs k)) = rectangularCoefficients := by
    funext i j k
    have h1 := @Equiv.apply_eq_iff_eq _ _ (finProdFinEquiv (m:=p) (n:=u)).symm i.1 k.1
    have h2 := @Equiv.apply_eq_iff_eq _ _ (finProdFinEquiv (m:=d) (n:=v)).symm i.2 j.1
    have h3 := @Equiv.apply_eq_iff_eq _ _ (finProdFinEquiv (m:=q) (n:=w)).symm j.2 k.2
    simp only [Prod.ext_iff] at h1 h2 h3
    simp only [box,rectangularCoefficients,splitPairs,weave_at,ite_mul,one_mul,zero_mul]
    split_ifs <;> first | rfl | grind
  rw [he] at h
  obtain ⟨a,b,c,hc⟩ := h
  exact rectRank_le ⟨⟨a,b,c,hc⟩⟩

theorem subadd (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx' : 0 ≤ x') (hy' : 0 ≤ y') (hz' : 0 ≤ z') :
    rankOmega (x+x') (y+y') (z+z') ≤ rankOmega x y z + rankOmega x' y' z' := by
  apply omega_le_of_upper
  apply ((weighted_growth hx hy hz).mul (weighted_growth hx' hy' hz')).upper.reduce
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h (a b : ℝ) : side (a+b) n ≤ side a n * side b n := by
    apply Nat.ceil_le.mpr
    rw [rpow_add (by positivity),Nat.cast_mul]
    exact mul_le_mul (side_ge _ _) (side_ge _ _) (by positivity) (by positivity)
  unfold weightedRank
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr ((rectRank_mono (h _ _) (h _ _) (h _ _)).trans rank_tensor)

theorem scale_le (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 < t) :
    rankOmega (t*x) (t*y) (t*z) ≤ t * rankOmega x y z := by
  apply omega_le_of_upper
  apply ((weighted_upper hx hy hz).reindex (side_growth ht.le) ht).reduce
  filter_upwards with n
  have h (a : ℝ) (ha : 0 ≤ a) : side (t*a) n ≤ side a (side t n) := by
    apply Nat.ceil_mono
    rw [rpow_mul (Nat.cast_nonneg _)]
    exact rpow_le_rpow (by positivity) (side_ge _ _) ha
  exact Nat.cast_le.mpr (rectRank_mono (h x hx) (h y hy) (h z hz))

theorem omega_scale (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    rankOmega (t*x) (t*y) (t*z) = t * rankOmega x y z := by
  rcases ht.eq_or_lt with ht|ht
  · subst t
    simp only [zero_mul]
    exact le_antisymm (by simpa using omega_le_of_upper (weighted_entrywise (le_refl 0) (le_refl 0) (le_refl 0))) (omega_nonneg le_rfl le_rfl le_rfl)
  refine le_antisymm (scale_le hx hy hz ht) ?_
  have h := scale_le (mul_nonneg ht.le hx) (mul_nonneg ht.le hy)
    (mul_nonneg ht.le hz) (inv_pos.mpr ht)
  simp only [inv_mul_cancel_left₀ ht.ne'] at h
  exact (le_inv_mul_iff₀ ht).mp h

theorem omega_le (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (h1 : 0 ≤ x') (h2 : 0 ≤ y') (h3 : 0 ≤ z') :
    rankOmega x y z ≤ rankOmega x' y' z' := by
  apply omega_le_of_upper
  apply (weighted_upper h1 h2 h3).reduce
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n h
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have hs {u v : ℝ} (h : u ≤ v) : side u n ≤ side v n :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hn h)
  exact Nat.cast_le.mpr (rectRank_mono (hs hx) (hs hy) (hs hz))

end MatrixComplexity.LimitedRandomness
