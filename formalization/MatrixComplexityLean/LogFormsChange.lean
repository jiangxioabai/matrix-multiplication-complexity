import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring

/-! # Eliminating one vector by an integral change of coordinates -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open Finset
variable {V I : Type} [AddCommGroup V] [Module ℚ V] {s : Finset I} {j : I} {f : I → V}

/-- Independence with coefficients indexed by the original ambient type. -/
def Free (s : Finset I) (f : I → V) : Prop :=
  ∀ c : I → ℚ, (∑ i ∈ s, c i • f i) = 0 → ∀ i ∈ s, c i = 0

open scoped Classical

theorem sum_drop {A : Type} [AddCommMonoid A] {u : I → A} (hj : j ∈ s)
    (hu : u j = 0) : ∑ i ∈ s.erase j, u i = ∑ i ∈ s, u i := by
  conv_rhs => rw [← Finset.sum_erase_add _ _ hj,hu,add_zero]

theorem Free.drop (h : Free s f) (hj : j ∈ s) : Free (s.erase j) f := by
  intro c he k hk
  let d i := if i = j then (0:ℚ) else c i
  have hv : ∑ i ∈ s, d i • f i = 0 := by
    rw [← sum_drop hj (show d j • f j = 0 by simp [d])]
    exact (sum_congr rfl fun i hi => by simp [d,(mem_erase.mp hi).1]).trans he
  simpa [d,(mem_erase.mp hk).1] using h d hv k (mem_erase.mp hk).2

theorem Free.nonzero (h : Free s f) (hj : j ∈ s) : f j ≠ 0 := by
  intro e
  have hv : ∑ i ∈ s, (if i = j then (1:ℚ) else 0) • f i = 0 := by
    simp [ite_smul,hj,e]
  simpa using h _ hv j hj

def alter (m : I → ℤ) (j : I) (f : I → V) (i : I) :=
  (m j : ℚ) • f i - (m i : ℚ) • f j

@[simp] theorem alter_self (m : I → ℤ) (j : I) (f : I → V) : alter m j f j = 0 :=
  sub_self _

theorem Free.alter (h : Free s f) (hj : j ∈ s) (m : I → ℤ) (hm : m j ≠ 0) :
    Free (s.erase j) (LogForms.alter m j f) := by
  intro c hc k hk
  rw [sum_drop hj (by simp : c j • LogForms.alter m j f j = 0)] at hc
  let b := ∑ i ∈ s, c i * (m i:ℚ)
  let a i := c i * (m j:ℚ) - if i = j then b else 0
  have hv : ∑ i ∈ s, a i • f i = 0 := by
    simp only [LogForms.alter,smul_sub,smul_smul,sum_sub_distrib,← Finset.sum_smul] at hc
    simp only [a,sub_smul,sum_sub_distrib,ite_smul,zero_smul,sum_ite_eq',hj,if_true]
    exact hc
  have he := h a hv k (mem_erase.mp hk).2
  rw [show a k = c k * (m j:ℚ) by simp [a,(mem_erase.mp hk).1]] at he
  exact (mul_eq_zero.mp he).resolve_right (Int.cast_ne_zero.mpr hm)

end MatrixComplexity.Functional.LogForms
