import MatrixComplexityLean.HigherGraph

/-! # From fixed graph powers to all sizes in the four-mode rank theorem -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open DeltaRule AsymptoticCosts
variable {r h : ℕ} {a b : ℝ}


theorem graph_upper (Z : WeightedGraph4) (ha : 0 < a) (hu : a ≤ 1) :
    Admissible (fun n => (quadRank (core n (side a n)):ℝ)) (price (max (a/2) (1/3))) := by
  let b := max (a/2) (1/3)
  have hb : 0 < b := (half_pos ha).trans_le (le_max_left _ _)
  obtain ⟨M,hm,hf⟩ := lemma_4_3 ha hu
  obtain ⟨R,hr,he⟩ := Growth.extend (M:=M) hm (half_pos ha)
  let T (n : ℕ) := max (R n) n
  have ht : Growth T 1 := hr.max Growth.nat
  intro ε hε
  obtain ⟨q,hq,hside⟩ := choose_base hb (show 0 < ε/10 by positivity)
  have hq' : 0 < q := by omega
  let x := Real.sqrt (b+ε/10)
  have hx : 0 < x := Real.sqrt_pos.mpr (by positivity)
  have hw : (q:ℝ) ≤ (q:ℝ)^(x*x⁻¹) := by rw [mul_inv_cancel₀ hx.ne',Real.rpow_one]
  have hh : (side b q:ℝ) ≤ (q:ℝ)^(x^2) := by
    rw [show x^2=b+ε/10 from Real.sq_sqrt (by positivity)]
    exact hside
  have hz := Z q q (side b q) hq hq' (side_pos _ hq') x x⁻¹ hx.le (by positivity)
    hw hh (ε/4) (by positivity)
  obtain ⟨hk,hg⟩ := larger_base ht hq
  have hpow := (PowerGrowth.rpow hg (price b + ε/2)).upper
  rw [one_mul] at hpow
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [hf,hk.eventually hz,
    eventually_le_rpow_of_admissible hpow (half_pos hε)] with n hn hn' hu'
  let k := Nat.clog q (T n)
  have hd : T n ≤ q^k := Nat.le_pow_clog hq _
  have h₁ : n ≤ q^k := (le_max_right (R n) n).trans hd
  have h₂ : M n ≤ side b q ^ k := by
    apply (he n).trans
    apply (side_mono (half_pos ha).le ((le_max_left _ _).trans hd)).trans
    apply le_trans _ (iter_side b)
    exact Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ q^k from one_le_pow₀ hq.le)) (le_max_left _ _))
  rw [one_mul]
  change ((↑(q^k:ℕ):ℝ)^(price b+ε/2)) ≤ (n:ℝ)^(price b+ε/2+ε/2) at hu'
  rw [Nat.cast_pow,add_assoc,add_halves] at hu'
  exact (Nat.cast_le.mpr (graph_restrict hn.some h₁ h₂)).trans <|
    hn'.trans <| (Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (by exact_mod_cast hq.le : (1:ℝ) ≤ q)) (price_step hb hε)).trans hu'

theorem proposition_5_2_four (H : Hypothesis21) (Z : WeightedGraph4)
    (ha : 0 < a) (hu : a ≤ 1) :
    PowerGrowth (fun n => (quadRank (core n (side a n)):ℝ)) (gamma a) ∧
    PowerGrowth (fun n => (quadBorder (core n (side a n)):ℝ)) (gamma a) := by
  have hw := graph_upper Z ha hu
  rw [price_value H ha hu] at hw
  have hl : LowerBound (fun n => (quadBorder (core n (side a n)):ℝ)) (gamma a) := by
    apply lowerBound_of_scaled_bound zero_lt_one
    filter_upwards [eventually_gt_atTop 1] with n hn
    rw [one_mul]
    exact four_lower ha.le hn
  have hm : ∀ᶠ n in atTop, (quadBorder (core n (side a n)):ℝ) ≤ quadRank (core n (side a n)) :=
    Eventually.of_forall fun _ => Nat.cast_le.mpr (border4_le _)
  exact ⟨⟨hw,fun ε he => ((hl ε he).and hm).mono fun _ h => h.1.trans h.2⟩,⟨hw.reduce hm,hl⟩⟩

end MatrixComplexity.TensorAttention
