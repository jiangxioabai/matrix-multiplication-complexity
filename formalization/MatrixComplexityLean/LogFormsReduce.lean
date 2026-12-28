import MatrixComplexityLean.LogFormsChange
import MatrixComplexityLean.LogFormsFamily

/-! # Eliminating a coefficient in a shortest dependence -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open Finset
variable {V R K I : Type} [AddCommGroup V] [Module ℚ V] [Field R] [Field K]
    [Algebra R K] [CharZero K] {s : Finset I} {j : I} {f : I → V} {c : I → K}

namespace Family

open scoped Classical
variable (A : Family R K V)

theorem erase (h : A.Relation f s c) (hj : j ∈ s)
    (hz : ∀ D, c j * A.defect D (f j) = 0) : A.Relation f (s.erase j) c := by
  intro D
  exact (sum_drop (u:=fun i => c i * A.defect D (f i)) hj (hz D)).trans (h D)

theorem reduced (h : A.Relation f s c) (hj : j ∈ s)
    (m : I → ℤ) (hm : ∑ i ∈ s, c i * (m i:K) = 0) :
    A.Relation (alter m j f) (s.erase j) c := by
  apply A.erase _ hj (fun D => by simp)
  intro D
  have eq (i) :
      c i * A.defect D (alter m j f i) =
        (m j:K) * (c i * A.defect D (f i)) - c i * (m i:K) * A.defect D (f j) := by
    simp only [alter,map_sub,map_smul,Rat.smul_def,Rat.cast_intCast]
    ring
  simp only [eq,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,h D,hm,mul_zero,
    zero_mul,sub_zero]

theorem normalize (h : A.Relation f s c) (hj : c j ≠ 0) :
    ∃ b : I → K, A.Relation f s b ∧ b j = 1 :=
  ⟨_,A.scale h (c j)⁻¹,inv_mul_cancel₀ hj⟩

end Family

end MatrixComplexity.Functional.LogForms
