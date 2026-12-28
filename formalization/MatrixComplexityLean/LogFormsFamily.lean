import MatrixComplexityLean.LogFormsInteger
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.FieldSimp

/-! # Logarithmic derivative defects and the commutator identity -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open Finset
variable {V R K I : Type} [AddCommGroup V] [Module ℚ V] [Field R] [Field K]
    [Algebra R K] [CharZero K] {s : Finset I} {j : I} {f : I → V} {c : I → K}

/-- The analytic content used by the independence argument. A moving
derivation is required for each nonzero vector, and must obey the
exponential rule on the whole family. -/
structure Family (R K V : Type) [Field R] [Field K] [Algebra R K] [CharZero K]
    [AddCommGroup V] [Module ℚ V] where
  x : V → K
  y : V → K
  nonzero : ∀ v, y v ≠ 0
  defect : Derivation R K K → V →ₗ[ℚ] K
  eval : ∀ D v, defect D v = D (y v) / y v - D (x v)
  move : ∀ v : V, v ≠ 0 → ∃ M : Derivation R K K,
    M (y v) ≠ 0 ∧ ∀ w, M (y w) = y w * M (x w)

namespace Family

variable (A : Family R K V)

theorem bracket (M D : Derivation R K K) (h : ∀ w, M (A.y w) = A.y w * M (A.x w))
    (v : V) : M (A.defect D v) = A.defect ⁅M,D⁆ v := by
  have hn := A.nonzero v
  simp only [A.eval,map_sub,M.leibniz_div,Derivation.commutator_apply,h,D.leibniz,smul_eq_mul]
  field_simp
  ring

def Relation (f : I → V) (s : Finset I) (c : I → K) :=
  ∀ D, ∑ i ∈ s, c i * A.defect D (f i) = 0

theorem differentiated (h : A.Relation f s c) (M : Derivation R K K)
    (hm : ∀ w, M (A.y w) = A.y w * M (A.x w)) :
    A.Relation f s (fun i => M (c i)) := by
  intro D
  have he := congrArg M (h D)
  simp only [map_sum,M.leibniz,A.bracket M D hm,smul_eq_mul,Finset.sum_add_distrib,
    h ⁅M,D⁆,zero_add,map_zero] at he
  simpa only [mul_comm] using he

theorem scale (h : A.Relation f s c) (k : K) :
    A.Relation f s (fun i => k * c i) := by
  intro D
  simp only [mul_assoc,← Finset.mul_sum,h D,mul_zero]

end Family

end MatrixComplexity.Functional.LogForms
