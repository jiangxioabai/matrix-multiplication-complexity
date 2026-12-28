import MatrixComplexityLean.TransformerCacheReduction
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Algebraic independence of the cache's exponential weights

Distinct monomials give distinct scalar frequencies. The coefficient
with the largest frequency cannot cancel: divide by its exponential
and take the limit at positive infinity.
-/

namespace MatrixComplexity.TransformerCacheUpdates

open Filter Set
open scoped BigOperators Topology Polynomial

noncomputable section

/-- No nonzero real polynomial vanishes on the displayed image. -/
def NoPolynomialRelation {A σ : Type*} (curve : A → σ → ℝ) : Prop :=
  ∀ p : MvPolynomial σ ℝ, (∀ t, MvPolynomial.eval (curve t) p = 0) → p = 0

section ExponentialCurve

variable {σ : Type*} [Fintype σ]

def monomialRate (rate : σ → ℝ) (exponent : σ →₀ ℕ) : ℝ := ∑ j, (exponent j : ℝ) * rate j

theorem eval_exponentialMonomial (rate : σ → ℝ) (exponent : σ →₀ ℕ) (c t : ℝ) :
    MvPolynomial.eval (fun j => Real.exp (rate j * t)) (MvPolynomial.monomial exponent c) =
      c * Real.exp (monomialRate rate exponent * t) := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    monomialRate, Finset.sum_mul, Real.exp_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem eval_exponentialPolynomial (rate : σ → ℝ) (p : MvPolynomial σ ℝ) (t : ℝ) :
    MvPolynomial.eval (fun j => Real.exp (rate j * t)) p =
      ∑ monomial ∈ p.support, p.coeff monomial * Real.exp (monomialRate rate monomial * t) := by
  calc
    _ = MvPolynomial.eval (fun j => Real.exp (rate j * t))
        (∑ a ∈ p.support, MvPolynomial.monomial a (p.coeff a)) := congrArg _ p.as_sum
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun a _ => eval_exponentialMonomial rate a (p.coeff a) t)

/-- Monomial frequencies injective implies algebraic independence of
the exponential coordinates on a single real parameter. -/
theorem exponentialCurve_noPolynomialRelation (rate : σ → ℝ)
    (hInj : Function.Injective (monomialRate rate)) :
    NoPolynomialRelation (fun (t : ℝ) j => Real.exp (rate j * t)) := by
  classical
  intro p hp
  by_contra hne
  let r := monomialRate rate
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image p.support r (MvPolynomial.support_nonempty.mpr hne)
  have hvan (t : ℝ) : (∑ u ∈ p.support, p.coeff u * Real.exp (r u * t)) = 0 := by
    rw [← eval_exponentialPolynomial rate p t]
    exact hp t
  have hscaled (t : ℝ) : (∑ u ∈ p.support, p.coeff u * Real.exp ((r u - r e) * t)) = 0 := by
    calc
      _ = Real.exp (-(r e) * t) * ∑ u ∈ p.support, p.coeff u * Real.exp (r u * t) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        calc
          _ = p.coeff u * (Real.exp (-(r e) * t) * Real.exp (r u * t)) := by
            rw [← Real.exp_add]
            congr 2 <;> ring
          _ = _ := by ring
      _ = _ := by rw [hvan, mul_zero]
  let lower : ℝ → ℝ := fun t => ∑ u ∈ p.support.erase e, p.coeff u * Real.exp ((r u - r e) * t)
  have hlower (t : ℝ) : lower t = -p.coeff e := by
    have h := Finset.sum_erase_add p.support (fun u => p.coeff u * Real.exp ((r u - r e) * t)) he
    rw [hscaled] at h
    simp only [sub_self, zero_mul, Real.exp_zero, mul_one] at h
    change lower t + p.coeff e = 0 at h
    linarith
  have hlim : Tendsto lower atTop (𝓝 0) := by
    have hterms : ∀ u ∈ p.support.erase e,
        Tendsto (fun t : ℝ => p.coeff u * Real.exp ((r u - r e) * t)) atTop (𝓝 0) := by
      intro u hu
      have hm := Finset.mem_erase.mp hu
      have hlt : r u < r e := lt_of_le_of_ne (hmax u hm.2) (fun h => hm.1 (hInj h))
      have ht : Tendsto (fun t : ℝ => (r u - r e) * t) atTop atBot :=
        (tendsto_const_mul_atBot_of_neg (sub_neg.mpr hlt)).mpr tendsto_id
      simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp ht).const_mul (p.coeff u)
    simpa [lower] using tendsto_finsetSum (p.support.erase e) hterms
  have hconst : Tendsto lower atTop (𝓝 (-p.coeff e)) :=
    tendsto_const_nhds.congr (fun t => (hlower t).symm)
  have hzero := tendsto_nhds_unique hlim hconst
  exact (MvPolynomial.mem_support_iff.mp he) (by linarith)

end ExponentialCurve

section PaperRates

def paperRateIndex {n m : ℕ} (u : Fin n × Fin m) : ℕ := u.1.val * m + u.2.val + 1

theorem paperRateIndex_injective (n m : ℕ) : Function.Injective (paperRateIndex (n := n) (m := m)) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  have hji := j.isLt
  have hlk := l.isLt
  have hs : i.val * m + j.val + 1 = k.val * m + l.val + 1 := h
  have hik : i.val = k.val := by
    rcases lt_trichotomy i.val k.val with hi | hi | hi
    · have hm : (i.val + 1) * m ≤ k.val * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hi)
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
    · exact hi
    · have hm : (k.val + 1) * m ≤ i.val * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hi)
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
  have hi' : i = k := Fin.ext hik
  subst k
  have h' : j = l := Fin.ext (by omega)
  subst l
  rfl

private def frequencyPolynomial {σ : Type*} [Fintype σ] (index : σ → ℕ) (weights : σ →₀ ℕ) :
    Polynomial ℚ :=
  ∑ j, Polynomial.C (weights j : ℚ) * Polynomial.X ^ index j

private theorem frequencyPolynomial_coeff {σ : Type*} [Fintype σ] (index : σ → ℕ)
    (hindex : Function.Injective index) (weights : σ →₀ ℕ) (j : σ) :
    (frequencyPolynomial index weights).coeff (index j) = (weights j : ℚ) := by
  classical
  simp only [frequencyPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    exact if_neg (fun h => hi (hindex h.symm))
  · simp

/-- The transcendence of ρ makes the sums with natural-coefficient
monomial exponents injective. -/
theorem powerMonomialRate_injective {σ : Type*} [Fintype σ] (index : σ → ℕ)
    (hindex : Function.Injective index) (ρ : ℝ) (hρ : Transcendental ℚ ρ) :
    Function.Injective (monomialRate (fun j => ρ ^ index j)) := by
  intro u v h
  have hEval (weights : σ →₀ ℕ) :
      Polynomial.aeval ρ (frequencyPolynomial index weights) =
        monomialRate (fun j => ρ ^ index j) weights := by
    simp [frequencyPolynomial, monomialRate, Polynomial.aeval_C, Polynomial.aeval_X]
  have he : frequencyPolynomial index u = frequencyPolynomial index v := by
    apply (transcendental_iff_injective.mp hρ)
    rw [hEval, hEval, h]
  ext j
  have hc := congrArg (fun p : Polynomial ℚ => p.coeff (index j)) he
  rw [frequencyPolynomial_coeff index hindex, frequencyPolynomial_coeff index hindex] at hc
  exact_mod_cast hc

theorem paperExpTable_noPolynomialRelation (m n : ℕ) (ρ : ℝ) (hρ : Transcendental ℚ ρ) :
    NoPolynomialRelation (fun t (u : Fin n × Fin m) =>
      hardExpTable (paperLambda (m := m) ρ) (paperKey ρ) t u.1 u.2) := by
  have h := exponentialCurve_noPolynomialRelation (fun u : Fin n × Fin m => ρ ^ paperRateIndex u)
    (powerMonomialRate_injective _ (paperRateIndex_injective n m) ρ hρ)
  simpa only [hardExpTable, Matrix.of_apply, paperFrequency, paperRateIndex] using h

/-- A real available to the paper's construction exists in (0,1). -/
theorem exists_transcendental_in_unit_interval : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ Transcendental ℚ ρ := by
  let logistic (x : ℝ) := Real.exp x / (1 + Real.exp x)
  have hpos (x : ℝ) : 0 < logistic x := div_pos (Real.exp_pos _) (by positivity)
  have hlt (x : ℝ) : logistic x < 1 := by
    apply (div_lt_one (show 0 < 1 + Real.exp x by positivity)).mpr
    linarith
  have hmono : StrictMono logistic := by
    intro x y hxy
    apply (div_lt_div_iff₀ (show 0 < 1 + Real.exp x by positivity)
      (show 0 < 1 + Real.exp y by positivity)).mpr
    nlinarith [Real.exp_lt_exp.mpr hxy]
  by_contra hnone
  have hSet : (Set.univ : Set ℝ) ⊆ logistic ⁻¹' {x : ℝ | IsAlgebraic ℚ x} := by
    intro x _
    by_contra h
    exact hnone ⟨logistic x, hpos x, hlt x, h⟩
  exact Set.not_countable_univ (((Algebraic.countable ℚ ℝ).preimage hmono.injective).mono hSet)

end PaperRates

section RationalNormalization

private def clearEvaluation {σ : Type*} (den : MvPolynomial σ ℝ)
    (num : σ → MvPolynomial σ ℝ) (p : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ e ∈ p.support, MvPolynomial.C (p.coeff e) *
    (∏ j ∈ e.support, num j ^ e j) * den ^ (p.totalDegree - e.sum fun _ v => v)

private theorem clearEvaluation_eval {σ : Type*} (den : MvPolynomial σ ℝ)
    (num : σ → MvPolynomial σ ℝ) (p : MvPolynomial σ ℝ) (x : σ → ℝ)
    (hd : MvPolynomial.eval x den ≠ 0) :
    MvPolynomial.eval x (clearEvaluation den num p) =
      MvPolynomial.eval x den ^ p.totalDegree *
        MvPolynomial.eval (fun j => MvPolynomial.eval x (num j) / MvPolynomial.eval x den) p := by
  classical
  let r := MvPolynomial.eval x den
  let z := fun j => MvPolynomial.eval x (num j) / r
  have hExpansion : MvPolynomial.eval z p =
      ∑ e ∈ p.support, MvPolynomial.eval z (MvPolynomial.monomial e (p.coeff e)) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
  change _ = r ^ p.totalDegree * MvPolynomial.eval z p
  rw [hExpansion, Finset.mul_sum]
  simp only [clearEvaluation, map_sum, map_mul, MvPolynomial.eval_C, map_prod, map_pow]
  apply Finset.sum_congr rfl
  intro e he
  simp only [MvPolynomial.eval_monomial, Finsupp.prod, z, div_pow, Finset.prod_div_distrib]
  rw [Finset.prod_pow_eq_pow_sum]
  change p.coeff e * (∏ j ∈ e.support, (MvPolynomial.eval x) (num j) ^ e j) *
      r ^ (p.totalDegree - e.sum fun _ v => v) =
    r ^ p.totalDegree *
      (p.coeff e * ((∏ j ∈ e.support, (MvPolynomial.eval x) (num j) ^ e j) / r ^ ∑ j ∈ e.support, e j))
  have hle : (∑ j ∈ e.support, e j) ≤ p.totalDegree := MvPolynomial.le_totalDegree he
  have hpow : r ^ p.totalDegree =
      r ^ (∑ j ∈ e.support, e j) * r ^ (p.totalDegree - (∑ j ∈ e.support, e j)) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  change _ * r ^ (p.totalDegree - (∑ j ∈ e.support, e j)) = _
  rw [hpow]
  have hr : r ≠ 0 := hd
  field_simp [hr] <;> ring

variable {I J : Type*} [Fintype I] [Fintype J]

def normalizePositiveRows (c : I → ℝ) (x : I × J → ℝ) (ij : I × J) : ℝ :=
  x ij / (c ij.1 + ∑ j, x (ij.1, j))

private def polynomialRowDen (c : I → ℝ) (i : I) : MvPolynomial (I × J) ℝ :=
  MvPolynomial.C (c i) + ∑ j : J, MvPolynomial.X (i, j)

private def polynomialCommonDen (c : I → ℝ) : MvPolynomial (I × J) ℝ :=
  ∏ i : I, polynomialRowDen c i

private noncomputable def polynomialCommonNum (c : I → ℝ) (ij : I × J) : MvPolynomial (I × J) ℝ :=
  open Classical in
  MvPolynomial.X ij * ∏ h ∈ Finset.univ.erase ij.1, polynomialRowDen c h

private theorem polynomialRowDen_eval (c : I → ℝ) (x : I × J → ℝ) (i : I) :
    MvPolynomial.eval x (polynomialRowDen c i) = c i + ∑ j : J, x (i, j) := by
  simp [polynomialRowDen]

private theorem polynomialCommonDen_pos (c : I → ℝ) (hc : ∀ i, 0 < c i) (x : I × J → ℝ)
    (hx : ∀ ij, 0 ≤ x ij) : 0 < MvPolynomial.eval x (polynomialCommonDen c) := by
  rw [polynomialCommonDen, map_prod]
  apply Finset.prod_pos
  intro i _
  rw [polynomialRowDen_eval]
  exact add_pos_of_pos_of_nonneg (hc i) (Finset.sum_nonneg fun j _ => hx (i, j))

private theorem normalizedPolynomial_ratio (c : I → ℝ) (hc : ∀ i, 0 < c i) (x : I × J → ℝ)
    (hx : ∀ ij, 0 ≤ x ij) :
    (fun ij => MvPolynomial.eval x (polynomialCommonNum c ij) /
      MvPolynomial.eval x (polynomialCommonDen c)) = normalizePositiveRows c x := by
  classical
  funext ij
  have hpos (i : I) : 0 < c i + ∑ j : J, x (i, j) :=
    add_pos_of_pos_of_nonneg (hc i) (Finset.sum_nonneg fun j _ => hx (i, j))
  have hrest : 0 < ∏ h ∈ Finset.univ.erase ij.1, (c h + ∑ j : J, x (h, j)) :=
    Finset.prod_pos (fun h _ => hpos h)
  simp only [polynomialCommonNum, polynomialCommonDen, map_mul, map_prod, MvPolynomial.eval_X,
    polynomialRowDen_eval, normalizePositiveRows]
  rw [← Finset.prod_erase_mul Finset.univ (fun h => c h + ∑ j : J, x (h, j)) (Finset.mem_univ ij.1)]
  field_simp [(hpos ij.1).ne', hrest.ne'] <;> ring

/-- Row regularization by positive constants preserves the absence
of polynomial relations on positive input curves. -/
theorem normalizePositiveRows_noPolynomialRelation {A : Type*} (c : I → ℝ) (hc : ∀ i, 0 < c i)
    (E : A → I × J → ℝ) (hE : NoPolynomialRelation E) (hpos : ∀ t ij, 0 ≤ E t ij) :
    NoPolynomialRelation (fun t => normalizePositiveRows c (E t)) := by
  classical
  intro p hp
  let q := clearEvaluation (polynomialCommonDen c) (polynomialCommonNum c) p
  have hq : q = 0 := by
    apply hE
    intro t
    dsimp only [q]
    rw [clearEvaluation_eval _ _ _ _ (polynomialCommonDen_pos c hc (E t) (hpos t)).ne',
      normalizedPolynomial_ratio c hc (E t) (hpos t), hp t, mul_zero]
  let ε : ℝ := 1 / ((Fintype.card J : ℝ) + 1)
  have hε : 0 < ε := by unfold ε; positivity
  apply MvPolynomial.funext_set (fun _ => Set.Ioo 0 ε) (fun _ => Set.Ioo_infinite hε)
  intro x hx
  have hbox (ij : I × J) : 0 < x ij ∧ x ij < ε := hx ij (Set.mem_univ _)
  let s := fun i : I => ∑ j : J, x (i, j)
  have hs (i : I) : s i < 1 := by
    calc
      s i ≤ ∑ _ : J, ε := Finset.sum_le_sum fun j _ => (hbox (i, j)).2.le
      _ = (Fintype.card J : ℝ) / ((Fintype.card J : ℝ) + 1) := by
        simp [ε, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let z : I × J → ℝ := fun ij => c ij.1 * x ij / (1 - s ij.1)
  have hz (ij : I × J) : 0 ≤ z ij :=
    (div_pos (mul_pos (hc ij.1) (hbox ij).1) (sub_pos.mpr (hs ij.1))).le
  have hzsum (i : I) : c i + ∑ j : J, z (i, j) = c i / (1 - s i) := by
    change c i + (∑ j : J, c i * x (i, j) / (1 - s i)) = _
    rw [← Finset.sum_div, ← Finset.mul_sum]
    change c i + c i * s i / (1 - s i) = _
    field_simp [(sub_pos.mpr (hs i)).ne'] <;> ring
  have hNorm : normalizePositiveRows c z = x := by
    funext ij
    rw [normalizePositiveRows, hzsum]
    unfold z
    field_simp [(hc ij.1).ne', (sub_pos.mpr (hs ij.1)).ne'] <;> ring
  have hd := (polynomialCommonDen_pos c hc z hz).ne'
  have he := clearEvaluation_eval (polynomialCommonDen c) (polynomialCommonNum c) p z hd
  rw [normalizedPolynomial_ratio c hc z hz, hNorm] at he
  change MvPolynomial.eval z q = _ at he
  rw [hq, map_zero] at he
  have hValue := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hd)
  simpa only [map_zero] using hValue

theorem paperHardAttention_noPolynomialRelation (m n : ℕ) (ρ : ℝ) (hρ : Transcendental ℚ ρ) :
    NoPolynomialRelation (fun t (ij : Fin n × Fin m) =>
      hardAttentionMatrix (paperLambda (m := m) ρ) (paperKey ρ) t ij.1 ij.2) := by
  let c := fun i : Fin n => (i.val : ℝ) + 2
  let E := fun t (ij : Fin n × Fin m) =>
    hardExpTable (paperLambda (m := m) ρ) (paperKey ρ) t ij.1 ij.2
  exact normalizePositiveRows_noPolynomialRelation c (fun _ => by dsimp [c]; positivity)
    E (paperExpTable_noPolynomialRelation m n ρ hρ) (fun _ _ => (Real.exp_pos _).le)

end RationalNormalization
end

end MatrixComplexity.TransformerCacheUpdates
