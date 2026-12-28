import MatrixComplexityLean.TrafficTripod
import MatrixComplexityLean.MemoryFormula

/-! # Optimizing the three-wire estimate, including degenerate faces -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

open AsymptoticCosts DeltaRule MemoryRecomputationAttention
variable {x y z a' b' c' τ : ℝ}

def curved (x y t : ℝ) := (x+y*t)*(2-t)

def slopeArms (h : τ ∈ Ioo (0:ℝ) 1) : Arms :=
  ⟨τ,τ,1-τ,h.1,h.1,sub_pos.mpr h.2⟩

theorem slope_value (h : τ ∈ Ioo (0:ℝ) 1) :
    (slopeArms h).scale = 2/(2-τ) := by
  have ha := h.1
  have hb := h.2
  simp only [slopeArms,Arms.scale]
  have hp : 0 < 1-τ := by linarith
  have hp' : 0 < 2-τ := by linarith
  field_simp
  <;> ring

theorem rank_face (H : SortedFormula) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    rankOmega x y x = 2*x + max (2*y-x) 0 ^ 2 / (4*y) := by
  rcases hy.eq_or_lt with e|e
  · subst y
    have h := omega_le_of_upper (weighted_entrywise hx (le_refl 0) hx)
    have he := (omega_pairs hx (le_refl 0) hx).2.2
    simp
    linarith
  exact outer_value H e hx

theorem optimum (H : SortedFormula) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ t ∈ Icc (0:ℝ) 1, rankOmega x y x = curved x y t ∧
      ∀ u ∈ Icc (0:ℝ) 1, curved x y u ≤ rankOmega x y x := by
  rw [rank_face H hx hy]
  by_cases he : 2*y ≤ x
  · rw [max_eq_right (by linarith)]
    refine ⟨0,left_mem_Icc.mpr zero_le_one,by simp [curved,mul_comm],?_⟩
    intro u hu
    simp [curved]
    nlinarith [mul_nonneg (sub_nonneg.mpr he) hu.1,mul_nonneg hy (sq_nonneg u)]
  have h : 0 < y := by linarith
  rw [max_eq_left (by linarith)]
  refine ⟨(2*y-x)/(2*y),⟨by apply div_nonneg <;> linarith,(div_le_one (by positivity)).mpr
    (by linarith)⟩,?_,?_⟩
  · unfold curved;field_simp;ring
  · intro u hu
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    unfold curved
    nlinarith [sq_nonneg (2*y-x-2*y*u)]

theorem rank_max (H : SortedFormula) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : τ ∈ Icc (0:ℝ) 1) : curved x y τ ≤ rankOmega x y x := by
  obtain ⟨_,_,_,h⟩ := optimum H hx hy
  exact h _ ht

theorem optimize {f : ℕ → ℝ} (H : SortedFormula) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, LowerBound f (μ+curved x y t)) :
    LowerBound f (μ+rankOmega x y x) := by
  intro ε hε
  have hv : ∃ t ∈ Ioo (0:ℝ) 1, rankOmega x y x - ε/2 < curved x y t := by
    by_contra! hn
    have hi : Continuous (curved x y) := by unfold curved; fun_prop
    have hh := closure_minimal (s:=Ioo (0:ℝ) 1) (t:={t | curved x y t ≤ rankOmega x y x - ε/2})
      (fun t ht => hn t ht) (isClosed_le hi continuous_const)
    rw [closure_Ioo zero_ne_one] at hh
    obtain ⟨t,ht,he,_⟩ := optimum H hx hy
    have hd : curved x y t ≤ rankOmega x y x - ε/2 := hh ht
    linarith
  obtain ⟨t,ht,hg⟩ := hv
  filter_upwards [h t ht _ (half_pos hε),eventually_ge_atTop (1:ℕ)] with n hn h1
  exact (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr h1) (by linarith)).trans hn

end MatrixComplexity.Communication
