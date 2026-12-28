import Mathlib.RingTheory.Smooth.Field
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-! # Extending a derivation by a lift to dual numbers -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open Algebra Differential TrivSqZeroExt

variable {R : Type} [CommRing R]

/-- Send a coefficient to its value and its first derivative. -/
def tangent (S : Type) [CommRing S] [Algebra R S] (d : Derivation ℤ R R) :
    R →+* TrivSqZeroExt S S where
  toFun x := inl (algebraMap R S x) + inr (algebraMap R S (d x))
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [fst_add,snd_add]
  map_mul' x y := by ext <;> simp [fst_mul,snd_mul,Derivation.leibniz,mul_comm]

theorem extend (S : Type) [CommRing S] [Algebra R S] [FormallySmooth R S]
    (d : Derivation ℤ R R) :
    ∃ D : Derivation ℤ S S, ∀ x, D (algebraMap R S x) = algebraMap R S (d x) := by
  letI : Algebra R (TrivSqZeroExt S S) := (tangent S d).toAlgebra
  let p : TrivSqZeroExt S S →ₐ[R] S :=
    { (fstHom ℤ S S).toRingHom with
      commutes' := fun a => by
        change (tangent S d a).fst = _
        simp [tangent,fst_add] }
  have hs : Function.Surjective p := fun x => ⟨inl x,rfl⟩
  have hk : IsNilpotent (RingHom.ker p.toRingHom) := by
    exact ⟨2,kerIdeal_sq S S⟩
  let f := FormallySmooth.liftOfSurjective (AlgHom.id R S) p hs hk
  have hf (x) : (f x).fst = x :=
    FormallySmooth.liftOfSurjective_apply (AlgHom.id R S) p hs hk x
  let g : S →+ S := {
    toFun := fun x => (f x).snd
    map_zero' := by simp
    map_add' := by intros; simp [snd_add] }
  let D : Derivation ℤ S S := Derivation.mk' g.toIntLinearMap (by
    intro x y
    change (f (x*y)).snd = x * (f y).snd + y * (f x).snd
    rw [map_mul,snd_mul,hf,hf]
    simp [mul_comm])
  refine ⟨D,fun x => ?_⟩
  change (f (algebraMap R S x)).snd = _
  rw [f.commutes]
  change (tangent S d x).snd = _
  simp [tangent,snd_add]

theorem extend_field (F L : Type) [Field F] [Field L] [Algebra F L] [CharZero F]
    [Algebra.IsAlgebraic F L] (d : Derivation ℤ F F) :
    ∃ D : Derivation ℤ L L, ∀ x, D (algebraMap F L x) = algebraMap F L (d x) := by
  letI : FormallyEtale F L := .of_isSeparable F L
  exact extend L d

end MatrixComplexity.Functional.LogForms
