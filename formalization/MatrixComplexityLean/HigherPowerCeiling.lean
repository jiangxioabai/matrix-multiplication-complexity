import MatrixComplexityLean.HigherCeiling

/-! # Grouped Kronecker powers and the asymptotic matrix-certificate bound -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


namespace Flatten

open Matrix
variable {h : ℕ}

def digits (n h : ℕ) : Fin (n^h) ≃ (Fin h → Fin n) := Fintype.equivOfCardEq (by simp)

def pick (t : Fin h) (x : Row (n^h) (d^h)) : Row n d :=
  (digits n h x.1 t,digits d h x.2 t)

def pickOut (t : Fin h) (z : Triple (n^h)) : Triple n :=
  (digits n h z.1 t,digits n h z.2.1 t,digits n h z.2.2 t)

def groupedPower (n d h : ℕ) : Format (n^h) (d^h) :=
  fun x => ∏ t, point (pick t x.1) (pick t x.2.1) (pick t x.2.2.1) (pickOut t x.2.2.2)

theorem grouped_power (n d h : ℕ) : groupedPower n d h = core (n^h) (d^h) := by
  funext x
  let q := x.1
  let k := x.2.1
  let r := x.2.2.1
  let z := x.2.2.2
  have he : (∀ t : Fin h, (pick t q).1 = (pickOut t z).1 ∧
      ((pick t k).1,(pick t r).1) = (pickOut t z).2 ∧ (pick t q).2 = (pick t k).2 ∧
        (pick t k).2 = (pick t r).2) ↔
      q.1 = z.1 ∧ (k.1,r.1) = z.2 ∧ q.2 = k.2 ∧ k.2 = r.2 := by
    simp only [pick,pickOut,Prod.ext_iff,forall_and,← funext_iff,Equiv.apply_eq_iff_eq]
  change (∏ t, point (pick t q) (pick t k) (pick t r) (pickOut t z)) = point q k r z
  by_cases h' : q.1 = z.1 ∧ (k.1,r.1) = z.2 ∧ q.2 = k.2 ∧ k.2 = r.2
  · conv_rhs => unfold point
    rw [if_pos h']
    exact Finset.prod_eq_one fun t _ => if_pos (he.mpr h' t)
  · conv_rhs => unfold point
    rw [if_neg h']
    obtain ⟨t,ht⟩ := not_forall.mp (mt he.mp h')
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

def powerCap (n d : ℕ) := max (n^3) (max (n^2*d) (n*d))

theorem power_bound (n d h : ℕ) (hn : 0 < n) :
    ceiling (n^h) (d^h) ≤ 16 * powerCap n d ^ h := by
  have h₁ : (n^3)^h ≤ powerCap n d ^ h := Nat.pow_le_pow_left (le_max_left _ _) h
  have h₂ : (n^2*d)^h ≤ powerCap n d ^ h :=
    Nat.pow_le_pow_left (le_max_of_le_right (le_max_left _ _)) h
  have h₃ : (n*d)^h ≤ powerCap n d ^ h :=
    Nat.pow_le_pow_left (le_max_of_le_right (le_max_right _ _)) h
  have h₀ : 1 ≤ powerCap n d ^ h := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) h₁
  rw [pow_right_comm] at h₁
  rw [mul_pow,pow_right_comm] at h₂
  rw [mul_pow] at h₃
  unfold ceiling
  linarith

def testRate {u v : ℕ → ℕ} (n d : ℕ)
    (L : ∀ h, Format (n^h) (d^h) →ₗ[ℝ] Block (u h) (v h)) (h : ℕ) :=
  (((L h (groupedPower n d h)).rank : ℝ) / capacity (L h)) ^ (1/(h:ℝ))

theorem corollary_E11 {u v : ℕ → ℕ} (hn : 0 < n)
    (L : ∀ h : ℕ, Format (n^h) (d^h) →ₗ[ℝ] Block (u h) (v h))
    (hc : ∀ h, 0 < capacity (L h)) :
    limsup (testRate n d L) atTop ≤ (powerCap n d : ℝ) := by
  have ht : Tendsto (fun h : ℕ => 1/(h:ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hx : Tendsto (fun h : ℕ => (16:ℝ)^(1/(h:ℝ)) * (powerCap n d:ℝ))
      atTop (𝓝 (powerCap n d:ℝ)) := by
    simpa using (((tendsto_const_nhds (x:=(16:ℝ))).rpow ht
      (Or.inl (by norm_num))).mul_const (powerCap n d:ℝ))
  have hb : IsBoundedUnder (· ≥ ·) atTop (testRate n d L) :=
    isBoundedUnder_of_eventually_ge (a:=0) (Eventually.of_forall fun _ => by
      unfold testRate; positivity)
  apply le_of_forall_pos_le_add
  intro ε hε
  apply limsup_le_of_le hb.isCoboundedUnder_le
  filter_upwards [eventually_gt_atTop 0,hx.eventually (gt_mem_nhds
    (lt_add_of_pos_right (powerCap n d:ℝ) hε))] with h hh hv
  have hp : 0 < (capacity (L h):ℝ) := by exact_mod_cast hc h
  have hw : ((L h (groupedPower n d h)).rank:ℝ)/capacity (L h) ≤ 16*(powerCap n d:ℝ)^h := by
    rw [div_le_iff₀ hp,grouped_power]
    exact_mod_cast (theorem_5_3 (L h)).trans (Nat.mul_le_mul_right _ (power_bound n d h hn))
  apply (Real.rpow_le_rpow (by positivity) hw (show 0 ≤ 1/(h:ℝ) by positivity)).trans
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul
    (Nat.cast_nonneg _),mul_one_div_cancel (by exact_mod_cast hh.ne'),Real.rpow_one]
  exact hv.le

end Flatten

end MatrixComplexity.TensorAttention
