import MatrixComplexityLean.HigherProjection
import Mathlib.RingTheory.PowerSeries.Log

/-! # Integrating a derivation in characteristic zero -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


namespace Lifting
open PowerSeries
variable [CharZero K]

def flow (D : Derivation ℝ K K) (x : K) : K⟦X⟧ :=
  PowerSeries.mk fun n => D^[n] x / (n.factorial : K)

theorem coeff_flow (D : Derivation ℝ K K) (x : K) (n : ℕ) :
    coeff n (flow D x) = D^[n] x / (n.factorial : K) := coeff_mk _ _

@[simp] theorem cc_flow (D : Derivation ℝ K K) (x : K) :
    constantCoeff (flow D x) = x := by simp [← coeff_zero_eq_constantCoeff,coeff_flow]

theorem flow_add (D : Derivation ℝ K K) (x y : K) :
    flow D (x+y) = flow D x + flow D y := by
  have h : ∀ n, D^[n] (x+y) = D^[n] x + D^[n] y := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]
  ext n
  simp only [coeff_flow,h,map_add,add_div]

theorem d_flow (D : Derivation ℝ K K) (x : K) :
    derivative (flow D x) = flow D (D x) := by
  ext n
  rw [coeff_derivative,coeff_flow,coeff_flow,Function.iterate_succ_apply,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hn : (n:K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

theorem flow_fixed (D : Derivation ℝ K K) {x : K} (hx : D x = 0) :
    flow D x = C x := by
  have hz : flow D 0 = 0 := by simpa using (flow_add D 0 0).symm
  apply derivative.ext
  · rw [d_flow,hx,hz,derivative_C]
  · simp

theorem flow_mul (D : Derivation ℝ K K) (x y : K) :
    flow D (x*y) = flow D x * flow D y := by
  ext n
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    have hn : (n:K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    apply mul_right_cancel₀ hn
    rw [← coeff_derivative,← coeff_derivative,d_flow,D.leibniz,derivative.leibniz]
    simp only [smul_eq_mul,d_flow,flow_add,map_add,ih]

def flowHom (D : Derivation ℝ K K) : K →+* K⟦X⟧ where
  toFun := flow D
  map_zero' := by rw [flow_fixed D (map_zero D),map_zero]
  map_one' := by rw [flow_fixed D D.map_one_eq_zero,map_one]
  map_add' := flow_add D
  map_mul' := flow_mul D

theorem uniqueness {f g v : K⟦X⟧} (hc : constantCoeff f = constantCoeff g)
    (hf : derivative f = f*v) (hg : derivative g = g*v) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa using hc
    | succ n =>
      have hn : (n:K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      apply mul_right_cancel₀ hn
      rw [← coeff_derivative,← coeff_derivative,hf,hg,coeff_mul,coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have he := Finset.mem_antidiagonal.mp hp
      rw [ih p.1 (by omega)]

theorem formal_log_exp {z : K⟦X⟧} (hz : constantCoeff z = 0) :
    logOf ((exp K).subst z) = z := by
  have hs := HasSubst.of_constantCoeff_zero' hz
  have he : HasSubst (exp K - 1) := HasSubst.of_constantCoeff_zero' (by simp [constantCoeff_exp])
  have h1 : subst z (1 : K⟦X⟧) = 1 := by rw [← coe_substAlgHom hs (R:=K),map_one]
  rw [logOf_eq,← h1,← subst_sub hs,← subst_comp_subst_apply he hs,
    subst_log_exp_sub_one,subst_X hs]

theorem flow_exp (D : Derivation ℝ K K) {g E a : K}
    (hE : D E = E * (D g + a)) (ha : D a = 0) :
    flow D E = C E * (exp K).subst (flow D g - C g + C a * PowerSeries.X) := by
  let z := flow D g - C g + C a * PowerSeries.X
  have hz : constantCoeff z = 0 := by simp [z]
  have hs := HasSubst.of_constantCoeff_zero' hz
  have he : constantCoeff ((exp K).subst z) = 1 := by
    rw [constantCoeff_eq,constantCoeff_subst_of_constantCoeff_zero hz,constantCoeff_exp,map_one]
  have hd : derivative z = flow D (D g + a) := by
    simp [z,Derivation.leibniz,smul_eq_mul,d_flow,flow_add,flow_fixed D ha,derivative_X]
  apply uniqueness (v:=flow D (D g + a))
  · rw [cc_flow,map_mul,he,mul_one,constantCoeff_C]
  · rw [d_flow,hE,flow_mul]
  · rw [derivative.leibniz,derivative_C,smul_zero,add_zero,smul_eq_mul,
      derivative_subst (hg:=hs),derivative_exp,hd,mul_assoc]

theorem flow_log (D : Derivation ℝ K K) {g E a : K}
    (hne : E ≠ 0) (hE : D E = E * (D g + a)) (ha : D a = 0) :
    flow D g = C g + logOf (flow D E * C E⁻¹) - C a * PowerSeries.X := by
  rw [flow_exp D hE ha,mul_right_comm,← map_mul,mul_inv_cancel₀ hne,map_one,one_mul,
    formal_log_exp (by simp)]
  ring

end Lifting

end MatrixComplexity.TensorAttention
