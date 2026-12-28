import MatrixComplexityLean.PowerGrowth

/-!
# Changing the scale in arithmetic cost estimates

All estimates hold eventually along the full sequence of integer sizes.
The reindexing results do not require monotone running times.
-/

noncomputable section

namespace MatrixComplexity.AsymptoticCosts

open Filter
open scoped Topology

variable {f g : ℕ → ℝ} {a b c : ℝ}

theorem Admissible.reduce (hf : Admissible f a) (h : ∀ᶠ n in atTop, g n ≤ f n) :
    Admissible g a := by
  intro ε hε
  obtain ⟨C,hC,he⟩ := hf _ hε
  exact ⟨C,hC,(h.and he).mono (fun _ hx => hx.1.trans hx.2)⟩

theorem Admissible.weaken (hf : Admissible f a) (hab : a ≤ b) : Admissible f b := by
  intro ε hε
  obtain ⟨C,hC,he⟩ := hf (b+ε-a) (by linarith)
  rw [show a+(b+ε-a) = b+ε by ring] at he
  exact ⟨C,hC,he⟩

theorem Admissible.add (hf : Admissible f a) (hg : Admissible g a) :
    Admissible (fun n => f n + g n) a := by
  intro ε hε
  obtain ⟨C,hC,hf⟩ := hf _ hε
  obtain ⟨D,hD,hg⟩ := hg _ hε
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [hf,hg] with n hn hm
  rw [add_mul]
  exact add_le_add hn hm

theorem Admissible.scale (hf : Admissible f a) (hc : 0 < c) :
    Admissible (fun n => c * f n) a := by
  intro ε hε
  obtain ⟨C,hC,he⟩ := hf _ hε
  refine ⟨c*C,mul_pos hc hC,?_⟩
  filter_upwards [he] with n hn
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hn hc.le

theorem Admissible.both (hf : Admissible f a) (hg : Admissible f b) : Admissible f (min a b) := by
  rcases le_total a b with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

theorem LowerBound.transfer (hf : LowerBound f a) (hc : 0 < c)
    (h : ∀ᶠ n in atTop, f n ≤ c * g n) : LowerBound g a := by
  intro ε hε
  have hpow : Tendsto (fun n : ℕ => (n:ℝ) ^ (ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hf _ (half_pos hε),h,hpow.eventually_ge_atTop c,eventually_ge_atTop 1]
    with n hn hn' hnc h1
  have hpos : 0 < (n:ℝ) := by exact_mod_cast h1
  apply le_of_mul_le_mul_left _ hc
  calc
    _ ≤ (n:ℝ)^(ε/2) * (n:ℝ)^(a-ε) := mul_le_mul_of_nonneg_right hnc (by positivity)
    _ = (n:ℝ)^(a-ε/2) := by rw [← Real.rpow_add hpos]; congr 1; ring
    _ ≤ _ := hn.trans hn'

theorem PowerGrowth.const (hc : 0 < c) : PowerGrowth (fun _ => c) 0 := by
  constructor
  · intro ε hε
    refine ⟨c,hc,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact le_mul_of_one_le_right hc.le (Real.one_le_rpow (by exact_mod_cast hn) (by linarith))
  · exact lowerBound_of_scaled_bound (inv_pos.mpr hc)
      (Eventually.of_forall (by intro n; simp [inv_mul_cancel₀ hc.ne']))

theorem PowerGrowth.rpow (hf : PowerGrowth f a) (b : ℝ) :
    PowerGrowth (fun n => f n ^ b) (a*b) := by
  obtain ⟨e,he,h⟩ := iff_error.mp hf
  refine iff_error.mpr ⟨fun n => e n * b,by simpa using he.mul_const b,?_⟩
  filter_upwards [h] with n hn
  rw [hn, ← Real.rpow_mul (Nat.cast_nonneg _), add_mul]

theorem PowerGrowth.pow (hf : PowerGrowth f a) (k : ℕ) :
    PowerGrowth (fun n => f n ^ k) (a*k) := by
  simpa only [Real.rpow_natCast] using hf.rpow k

theorem PowerGrowth.scale (hf : PowerGrowth f a) (hc : 0 < c) :
    PowerGrowth (fun n => c*f n) a := by
  simpa only [zero_add] using (PowerGrowth.const hc).mul hf

theorem PowerGrowth.floor (hf : PowerGrowth f a) (h : ∀ᶠ n in atTop, 1 ≤ f n) :
    PowerGrowth (fun n => (⌊f n⌋₊:ℝ)) a := by
  refine ⟨hf.upper.reduce ?_,hf.lower.transfer (show (0:ℝ)<2 by norm_num) ?_⟩
  · exact h.mono fun n hn => Nat.floor_le (zero_le_one.trans hn)
  filter_upwards [h] with n hn
  have h1 : 1 ≤ (⌊f n⌋₊:ℝ) := Nat.one_le_cast.mpr (Nat.le_floor (by simpa using hn))
  linarith [Nat.lt_floor_add_one (f n)]

theorem PowerGrowth.ceil (hf : PowerGrowth f a) (h : ∀ᶠ n in atTop, 1 ≤ f n) :
    PowerGrowth (fun n => (⌈f n⌉₊:ℝ)) a := by
  refine hf.mono (hf.scale (show (0:ℝ)<2 by norm_num)) (Eventually.of_forall (fun _ => Nat.le_ceil _)) ?_
  filter_upwards [h] with n hn
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans hn)]

theorem PowerGrowth.div (hf : PowerGrowth f a) (hg : PowerGrowth g b) :
    PowerGrowth (fun n => f n / g n) (a-b) := by
  simpa only [Real.rpow_neg_one, mul_neg_one, sub_eq_add_neg, div_eq_mul_inv] using hf.mul (hg.rpow (-1))

theorem PowerGrowth.reindex {m : ℕ → ℕ} (hf : PowerGrowth f a)
    (hm : PowerGrowth (fun n => (m n:ℝ)) b) (hb : 0 < b) :
    PowerGrowth (fun n => f (m n)) (b*a) := by
  obtain ⟨u,hu,h⟩ := iff_error.mp hf
  obtain ⟨v,hv,h'⟩ := iff_error.mp hm
  have ht : Tendsto m atTop atTop := tendsto_natCast_atTop_iff.mp (hm.tendsto hb)
  have h₁ : Tendsto (fun n => b + v n) atTop (𝓝 b) := by simpa using hv.const_add b
  have h₂ : Tendsto (fun n => a + u (m n)) atTop (𝓝 a) := by
    simpa [Function.comp_def] using (hu.comp ht).const_add a
  refine iff_error.mpr ⟨fun n => (b+v n)*(a+u (m n))-b*a,by simpa using (h₁.mul h₂).sub_const (b*a),?_⟩
  filter_upwards [ht.eventually h,h'] with n h1 h2
  rw [h1,h2,← Real.rpow_mul (Nat.cast_nonneg _),add_sub_cancel]

theorem Admissible.reindex {m : ℕ → ℕ} (hf : Admissible f a)
    (hm : PowerGrowth (fun n => (m n:ℝ)) b) (hb : 0 < b) :
    Admissible (fun n => f (m n)) (b*a) := by
  have ht : Tendsto m atTop atTop := tendsto_natCast_atTop_iff.mp (hm.tendsto hb)
  intro ε hε
  let δ := ε / 2 / b
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hC,h⟩ := (hm.rpow (a+δ)).upper _ (half_pos hε)
  rw [show b*(a+δ)+ε/2=b*a+ε by unfold δ; field_simp; ring] at h
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually (eventually_le_rpow_of_admissible hf hd),h] with n hn he
  exact hn.trans he

end MatrixComplexity.AsymptoticCosts
