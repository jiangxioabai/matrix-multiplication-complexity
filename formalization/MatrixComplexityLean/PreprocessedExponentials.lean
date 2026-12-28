import MatrixComplexityLean.PreprocessedDimension

/-!
# Clearing the rational denominators with one exponential per basis vector

Only the width of the exponential layer matters. Its integer powers
are implemented by actual rational programs on the positive orthant.
-/

noncomputable section

namespace MatrixComplexity.PreprocessedAttention

open Set CircuitWork Functional ArithmeticFormula Module MeasureTheory

variable {b n d r : ℕ} {k : Keys n d} {v : Fin (n+1) → ℝ}

theorem integer_weights {I J : Type} [Fintype I] [Fintype J] (c : I → J → ℚ) :
    ∃ M : ℕ, 0 < M ∧ ∃ m : I → J → ℤ, ∀ i j, (c i j:ℝ) = (m i j:ℝ) / M := by
  let f (p : I × J) := (c p.1 p.2).den
  let M := ∏ p, f p
  have hm : 0 < M := Finset.prod_pos (fun _ _ => Rat.den_pos _)
  have hd (i : I) (j : J) : (c i j).den ∣ M :=
    Finset.dvd_prod_of_mem f (Finset.mem_univ (i,j))
  choose q hq using hd
  refine ⟨M,hm,fun i j => (c i j).num * q i j,?_⟩
  intro i j
  rw [eq_div_iff (by positivity : (M:ℝ) ≠ 0),hq i j,Rat.cast_def]
  push_cast
  rw [← mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast (c i j).den_pos.ne')]

theorem key_generators (k : Keys n d) :
    ∃ (W : Fin (keyDimension k) → Fin (d+1) → ℝ) (m : Fin n → Fin (keyDimension k) → ℤ),
      ∀ j a, keyDiff k j a = ∑ l, (m j l:ℝ)*W l a := by
  let B := Module.finBasis ℚ (keySpan k)
  let y (j : Fin n) : keySpan k := ⟨keyDiff k j,Submodule.subset_span ⟨j,rfl⟩⟩
  let c (j : Fin n) (l : Fin (keyDimension k)) := B.repr (y j) l
  obtain ⟨M,hM,m,hm⟩ := integer_weights c
  refine ⟨fun l a => (B l).val a / M,m,?_⟩
  intro j a
  have he := congrArg (keySpan k).subtype (B.sum_repr (y j))
  rw [map_sum] at he
  have ht := congrFun he a
  simp only [Finset.sum_apply,map_smul,Submodule.subtype_apply,Pi.smul_apply,Rat.smul_def] at ht
  refine ht.symm.trans ?_
  apply Finset.sum_congr rfl
  intro l _
  change (c j l:ℝ) * (B l).val a = _
  rw [hm j l]
  ring

def expLayer (b : ℕ) (W : Fin r → Fin (d+1) → ℝ)
    (x : Query b d) (p : Fin b × Fin r) : ℝ :=
  Real.exp (∑ a, x (p.1,a) * W p.2 a)

theorem expLayer_tc (b : ℕ) (W : Fin r → Fin (d+1) → ℝ) :
    TC univ (expLayer b W) (b*r) := by
  have h : TC univ (fun (x : Query b d) (p : Fin b × Fin r) => ∑ a, x (p.1,a) * W p.2 a) 0 :=
    tc_rational fun p => RationalOutput.sum (fun a =>
      (RationalOutput.coord _ (p.1,a)).mul (RationalOutput.const _ (W p.2 a))) _
  simpa only [zero_add,Fintype.card_prod,Fintype.card_fin] using! tc_exps h

def integralMonomial (m : Fin r → ℤ) (y : Data (Fin b × Fin r)) (i : Fin b) : ℝ :=
  ∏ l, (y (i,l)^(m l).toNat / y (i,l)^(-m l).toNat)

theorem integralMonomial_eval {W : Fin r → Fin (d+1) → ℝ} {m : Fin r → ℤ}
    {j : Fin n} (he : ∀ a, keyDiff k j a = ∑ l, (m l:ℝ)*W l a)
    (i : Fin b) (x : Query b d) :
    integralMonomial m (expLayer b W x) i = Real.exp (differences b k x (i,j)) := by
  have h (l : Fin r) (z : ℝ) : Real.exp z ^ (m l).toNat / Real.exp z ^ (-m l).toNat =
      Real.exp ((m l:ℝ)*z) := by
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_sub,← sub_mul]
    have hh : ((m l).toNat:ℝ) - ((-m l).toNat:ℝ) = (m l:ℝ) := by
      exact_mod_cast Int.toNat_sub_toNat_neg (m l)
    rw [hh]
  change (∏ l, Real.exp (∑ a, x (i,a) * W l a) ^ (m l).toNat /
    Real.exp (∑ a, x (i,a) * W l a) ^ (-m l).toNat) = _
  simp_rw [h]
  rw [← Real.exp_sum,differences,Matrix.mul_apply]
  change Real.exp _ = Real.exp (∑ a, x (i,a) * keyDiff k j a)
  congr 1
  simp_rw [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem transcendental_upper (b : ℕ) (k : Keys n d) (v : Fin (n+1) → ℝ) :
    TC univ (answer b k v) (b * keyDimension k) := by
  obtain ⟨W,m,hm⟩ := key_generators k
  let V := range (expLayer b W)
  let w (j : Fin n) (i : Fin b) (y : Data (Fin b × Fin (keyDimension k))) :=
    integralMonomial (m j) y i
  have he (j : Fin n) (i : Fin b) (x : Query b d) :
      w j i (expLayer b W x) = Real.exp (differences b k x (i,j)) :=
    integralMonomial_eval (hm j) i x
  have hw (i : Fin b) (j : Fin n) : RationalOutput V (w j i) := by
    apply RationalOutput.prod (p := fun l y =>
      y (i,l)^(m j l).toNat / y (i,l)^(-m j l).toNat)
    intro l
    have hp := RationalOutput.coord V (i,l)
    apply (hp.pow _).div (hp.pow _)
    rintro _ ⟨x,rfl⟩
    exact pow_ne_zero _ (Real.exp_pos _).ne'
  let g (y : Data (Fin b × Fin (keyDimension k))) (i : Fin b) :=
    (v 0 + ∑ j, w j i y * v j.succ) / (1 + ∑ j, w j i y)
  have hg : TC V g 0 := by
    apply tc_rational
    intro i
    apply ((RationalOutput.const V (v 0)).add (RationalOutput.sum
      (fun j => (hw i j).mul (RationalOutput.const _ (v j.succ))) _)).div
      ((RationalOutput.const V 1).add (RationalOutput.sum (hw i) _))
    rintro _ ⟨x,rfl⟩
    simp_rw [he]
    exact (add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)).ne'
  apply ((expLayer_tc b W).compOn hg (fun x _ => mem_range_self x)).congrOn
  intro x _ i
  dsimp only [g]
  simp_rw [he]
  exact batched_referenceReadout_correct (queries x) (keyMatrix k) v i

/-- Theorem 6.2 on any nonempty open set. Existence at the threshold
and necessity for every competitor identify the minimum. -/
theorem transcendental_minimum (hk : GenericPreprocessedKeys k)
    (hv : ∃ i j, v i ≠ v j) (b : ℕ) (U : Set (Query b d)) (ho : IsOpen U) (hu : U.Nonempty) :
    IsLeast {s | TC U (answer b k v) s} (b * keyDimension k) :=
  ⟨(transcendental_upper b k v).restrict (subset_univ _),
    fun _ h => transcendental_lower ho hu hk hv h⟩

theorem transcendental_generic (n d : ℕ) :
    ∀ᵐ k : Keys n d, ∀ v : Fin (n+1) → ℝ, (∃ i j, v i ≠ v j) →
      ∀ b : ℕ, ∀ U : Set (Query b d), IsOpen U → U.Nonempty →
        IsLeast {s | TC U (answer b k v) s} (b*n) := by
  filter_upwards [generic_keyDimension n d,ae_genericPreprocessedKeys (n+1) d] with k h hk
  intro v hv b U ho hu
  have ht := transcendental_minimum hk hv b U ho hu
  rwa [h] at ht

end MatrixComplexity.PreprocessedAttention
