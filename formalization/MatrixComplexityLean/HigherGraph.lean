import MatrixComplexityLean.HigherQuad

/-! # Monomial restriction from the weighted four-vertex complete graph -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open DeltaRule AsymptoticCosts
variable {r h : ℕ} {a b : ℝ}


abbrev Vtx (n m : ℕ) := Fin n × Pair m

/-- Weighted K4, with three star edges of size n and three triangle edges of size m. -/
def complete (n m : ℕ) : Quad (Vtx n m) (Vtx n m) (Vtx n m) (Triple n) :=
  fun w => if w.1.1 = w.2.2.2.1 ∧ (w.2.1.1,w.2.2.1.1) = w.2.2.2.2 ∧
    w.1.2.2 = w.2.1.2.1 ∧ w.2.1.2.2 = w.2.2.1.2.2 ∧ w.2.2.1.2.1 = w.1.2.1 then 1 else 0

/-- One-vector completely positive certificate of Zhou (2026), Theorem 1.2,
restricted to K4 with two edge sizes. The rate is for powers of a fixed
graph tensor, using the logarithm to base q to measure edge capacities. -/
def WeightedGraph4 : Prop :=
  ∀ (q n m : ℕ), 1 < q → 0 < n → 0 < m → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
    (n:ℝ) ≤ (q:ℝ)^(x*y) → (m:ℝ) ≤ (q:ℝ)^(x^2) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k : ℕ in atTop, (quadRank (complete (n^k) (m^k)):ℝ) ≤
        ((q:ℝ)^k)^((3*x+y)^2/4+ε)

theorem graph_restrict {N M : ℕ} (F : Triangles m d) (hn : n ≤ N) (hm : m ≤ M) :
    quadRank (core n d) ≤ quadRank (complete N M) := by
  obtain ⟨A,B,C,D,h⟩ := quad_spec (complete N M)
  let f := Fin.castLE hn
  let g := Fin.castLE hm
  apply quad_le
  refine ⟨fun t a => A t (f a.1,g (F.i a.2),g (F.p a.2)),
    fun t b => B t (f b.1,g (F.p b.2),g (F.r b.2)),
    fun t c => C t (f c.1,g (F.i c.2),g (F.r c.2)),
    fun t z => D t (f z.1,f z.2.1,f z.2.2),?_⟩
  intro a b c z
  rw [← h]
  have hh : (F.p a.2 = F.p b.2 ∧ F.r b.2 = F.r c.2 ∧ F.i c.2 = F.i a.2) ↔
      a.2 = b.2 ∧ b.2 = c.2 := by
    constructor
    · exact fun h => F.exactness _ _ _ h.1 h.2.1 h.2.2
    · rintro ⟨h₁,h₂⟩
      rw [h₁,h₂]; simp
  simp only [core,point,complete,f,g,Prod.ext_iff,Fin.castLE_inj,hh]

theorem choose_base (hb : 0 < b) {ε : ℝ} (he : 0 < ε) :
    ∃ q : ℕ, 1 < q ∧ (side b q:ℝ) ≤ (q:ℝ)^(b+ε) := by
  obtain ⟨q,hq,hh⟩ := ((eventually_gt_atTop (1:ℕ)).and
    (eventually_le_rpow_of_admissible (side_growth hb.le).upper he)).exists
  exact ⟨q,hq,hh⟩

def price (b : ℝ) := (3*Real.sqrt b + (Real.sqrt b)⁻¹)^2/4

theorem price_expand (hb : 0 < b) : price b = (9*b+6+b⁻¹)/4 := by
  let x := Real.sqrt b
  have hx : 0 < x := Real.sqrt_pos.mpr hb
  calc
    _ = (9*x^2+6+(x^2)⁻¹)/4 := by change (3*x+x⁻¹)^2/4 = _; field_simp; ring
    _ = _ := by rw [show x^2=b from Real.sq_sqrt hb.le]

theorem price_step (hb : 0 < b) {ε : ℝ} (he : 0 < ε) :
    price (b+ε/10)+ε/4 ≤ price b+ε/2 := by
  rw [price_expand (by positivity),price_expand hb]
  have h := one_div_le_one_div_of_le hb (show b ≤ b+ε/10 by linarith)
  simp only [one_div] at h
  linarith

theorem price_value (H : Hypothesis21) (ha : 0 < a) (hu : a ≤ 1) :
    price (max (a/2) (1/3)) = gamma a := by
  rw [gamma_value H ha.le hu]
  by_cases ht : a/2 ≤ 1/3
  · rw [max_eq_right ht,price_expand (by norm_num),max_eq_right (by linarith)]
    norm_num
  · rw [max_eq_left (le_of_not_ge ht),price_expand (half_pos ha),max_eq_left (by linarith)]
    field_simp
    ring

theorem iter_side {q k : ℕ} (b : ℝ) : side b (q^k) ≤ (side b q)^k := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow,Nat.cast_pow,← Real.rpow_pow_comm (Nat.cast_nonneg q)]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg q) _) (side_ge _ _) _

theorem larger_base {T : ℕ → ℕ} (ht : Growth T 1) {q : ℕ} (hq : 1 < q) :
    Tendsto (fun n => Nat.clog q (T n)) atTop atTop ∧
    Growth (fun n => q ^ Nat.clog q (T n)) 1 := by
  have h : Tendsto T atTop atTop := tendsto_natCast_atTop_iff.mp
    (PowerGrowth.tendsto ht zero_lt_one)
  constructor
  · apply tendsto_atTop.2
    intro k
    filter_upwards [h.eventually (eventually_gt_atTop (q^k))] with n hn
    exact ((Nat.lt_clog_iff_pow_lt hq).mpr hn).le
  · apply PowerGrowth.mono ht (PowerGrowth.scale ht
      (show 0 < (q:ℝ) by exact_mod_cast show 0 < q by omega))
    · exact Eventually.of_forall fun n => Nat.cast_le.mpr (Nat.le_pow_clog hq _)
    filter_upwards [h.eventually (eventually_gt_atTop 1)] with n hn
    have hpos : 0 < Nat.clog q (T n) := (Nat.lt_clog_iff_pow_lt hq).mpr (by simpa using hn)
    have hc : q ^ Nat.clog q (T n) ≤ q * T n := by
      calc
        _ = q ^ (Nat.clog q (T n) - 1 + 1) := by rw [Nat.sub_add_cancel hpos]
        _ = q * q^(Nat.clog q (T n) - 1) := by rw [pow_succ,Nat.mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self hq hn).le
    exact_mod_cast hc

end MatrixComplexity.TensorAttention
