import MatrixComplexityLean.MemoryTradeoff

/-! # Conditional closed form and thresholds for arbitrary sequences -/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention

open CircuitWork ArithmeticInputCode MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler
open Set

variable {n d q : ℕ}

open CircuitWork AsymptoticCosts DeltaRule Functional Filter
open scoped Topology
variable {a b x y : ℝ} {M : ℕ → ℕ}

/-- The announced formula assumed in Corollary 2.5, on positive ordered
triples only. The case of a zero outer weight is proved separately. -/
def SortedFormula : Prop := ∀ x y z : ℝ, z > 0 → z ≤ y → y ≤ x →
  rankOmega x y z = x+y + max ((x+y)*z-x*y) 0 ^ 2 / (4*x*y*z)

def explicit (a b : ℝ) := max 2 (2*b + max (2*a-b) 0 ^ 2 / (4*a))

theorem outer_value (H : SortedFormula) (ha : 0 < a) (hb : 0 ≤ b) :
    rankOmega b a b = 2*b + max (2*a-b) 0 ^ 2 / (4*a) := by
  rcases hb.eq_or_lt with he|hb'
  · subst b
    rw [rankOmega_outer_zero ha.le,max_eq_left (by linarith)]
    field_simp
    <;> ring
  rcases le_total b a with he|he
  · rw [rankOmega_rotate,H _ _ _ hb' le_rfl he,
      show (a+b)*b-a*b=b^2 by ring,max_eq_left (sq_nonneg _),max_eq_left (by linarith)]
    field_simp
    <;> ring
  rw [rankOmega_symm,rankOmega_rotate,rankOmega_rotate a,H _ _ _ ha he le_rfl,
    show (b+b)*a-b*b=b*(2*a-b) by ring,← mul_zero b,← mul_max_of_nonneg _ _ hb]
  field_simp
  <;> ring

theorem explicit_tradeoff (H : SortedFormula) (ha : 0 < a) (hb : 0 ≤ b) :
    tradeoff a b = explicit a b := by rw [tradeoff,outer_value H ha hb]; rfl

theorem explicit_limsup (H : SortedFormula)
    (ha : 0 < a) (hau : a ≤ 1) (M : ℕ → ℕ) :
    logExponent (cost a M) = explicit a (limsup (rate M) atTop) := by
  rw [memory_limsup ha hau,rate_eq]
  exact explicit_tradeoff H ha (effective_exp M).1

theorem small_width (H : SortedFormula) (ha : 0 < a)
    (hs : a ≤ 1/2) (M : ℕ → ℕ) : PowerGrowth (cost a M) 2 := by
  rw [floor_iff ha (by linarith) M,rate_eq,← logExponent,explicit_tradeoff H ha (effective_exp M).1]
  let b := logExponent (effective M)
  obtain ⟨hl,hu⟩ : 0 ≤ b ∧ b ≤ 1 := effective_exp M
  apply max_eq_left
  change 2*b + max (2*a-b) 0 ^ 2 / (4*a) ≤ 2
  rcases le_total (2*a) b with he|he
  · rw [max_eq_right (by linarith)]
    norm_num
    <;> linarith
  rw [max_eq_left (by linarith)]
  have ht : 2*a+b ≤ 4*a := by linarith
  have hi := pow_le_pow_left₀ (show 0 ≤ 2*a+b by linarith) ht 2
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  nlinarith

theorem wide_value (ha : 1/2 < a) (hb : b ≤ 1) :
    explicit a b = max 2 ((2*a+b)^2 / (4*a)) := by
  have hp : 0 < a := by linarith
  rw [explicit,max_eq_left (by linarith : 0 ≤ 2*a-b)]
  congr 1
  field_simp
  <;> ring

theorem target_exponent (H : SortedFormula)
    (ha : 1/2 < a) (hau : a ≤ 1) (M : ℕ → ℕ) {ρ : ℝ} (hp : 2 ≤ ρ) :
    logExponent (cost a M) ≤ ρ ↔ limsup (rate M) atTop ≤ Real.sqrt (4*a*ρ) - 2*a := by
  have h0 : 0 < a := by linarith
  rw [explicit_limsup H h0 hau,rate_eq]
  have he : limsup (logRate (effective M)) atTop ≤ 1 := (effective_exp M).2
  have he' : 0 ≤ limsup (logRate (effective M)) atTop := (effective_exp M).1
  rw [wide_value ha he,max_le_iff,and_iff_right hp,div_le_iff₀ (by positivity),
    le_sub_iff_add_le',Real.le_sqrt (by positivity) (by positivity),mul_comm ρ]

theorem wide_quadratic (H : SortedFormula)
    (ha : 1/2 < a) (hau : a ≤ 1) (M : ℕ → ℕ) :
    PowerGrowth (cost a M) 2 ↔ limsup (rate M) atTop ≤ Real.sqrt (8*a) - 2*a := by
  have h0 : 0 < a := by linarith
  rw [floor_iff h0 hau,← memory_limsup h0 hau,
    show 8*a = 4*a*2 by ring,← target_exponent H ha hau M le_rfl]
  exact ⟨fun h => h.le,fun h => h.antisymm
    ((cost_floor _ _).le_logExponent (all_costs_upper h0 hau M))⟩

end MatrixComplexity.MemoryRecomputationAttention
