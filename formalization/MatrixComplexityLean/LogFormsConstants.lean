import MatrixComplexityLean.LogFormsExtend

/-! # Constants of a derivation and algebraic elements -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open Differential IntermediateField

variable {R S K : Type} [Field R] [Field S] [Field K] [Algebra R S] [Algebra R K]

/-- Algebraic elements over a field of constants are constant. -/
theorem vanish [Algebra.IsSeparable R S] (i : S →ₐ[R] K) (D : Derivation ℤ K K)
    (h : ∀ a, D (algebraMap R K a) = 0) (s : S) : D (i s) = 0 := by
  letI : Differential R := ⟨0⟩
  letI : Differential S := ⟨0⟩
  letI : Differential K := ⟨D⟩
  haveI : DifferentialAlgebra R K :=
    ⟨fun x => (h x).trans (map_zero (algebraMap R K)).symm⟩
  haveI : DifferentialAlgebra R S :=
    ⟨fun _ => (map_zero (algebraMap R S)).symm⟩
  exact (algHom_deriv' i i.injective s).symm.trans (map_zero i)

theorem vanish_over [Algebra.IsSeparable R S] (i : S →ₐ[R] K) (D : Derivation R K K)
    (s : S) : D (i s) = 0 :=
  vanish i (D.restrictScalars ℤ) D.map_algebraMap s

def constants (D : Derivation R K K) : IntermediateField R K where
  carrier := {x | D x = 0}
  zero_mem' := map_zero D
  one_mem' := D.map_one_eq_zero
  add_mem' := by
    intro a b ha hb
    change D a = 0 at ha
    change D b = 0 at hb
    change D (a+b) = 0
    rw [map_add,ha,hb,add_zero]
  mul_mem' := by
    intro a b ha hb
    change D a = 0 at ha
    change D b = 0 at hb
    change D (a*b) = 0
    rw [D.leibniz,ha,hb,smul_zero,smul_zero,add_zero]
  inv_mem' := by
    intro a ha
    change D a = 0 at ha
    change D a⁻¹ = 0
    rw [D.leibniz_inv,ha,smul_zero]
  algebraMap_mem' := D.map_algebraMap

theorem moving [CharZero K] {D : Derivation R K K} {z : K} (h : D z ≠ 0) :
    Transcendental (constants D) z := by
  intro ha
  let C := constants D
  let L := C⟮z⟯
  haveI : FiniteDimensional C L := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  exact h (vanish L.val (D.restrictScalars ℤ) (fun a => a.property) (AdjoinSimple.gen C z))

/-- Change the base to a field on which the derivation vanishes. -/
def over (R : Type) [Field R] [Algebra R K] (D : Derivation ℤ K K)
    (h : ∀ a, D (algebraMap R K a) = 0) : Derivation R K K where
  toFun := D
  map_add' := D.map_add
  map_smul' a x := by
    rw [Algebra.smul_def,D.leibniz,h,smul_zero,add_zero,smul_eq_mul]
    exact (Algebra.smul_def ..).symm
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

end MatrixComplexity.Functional.LogForms
