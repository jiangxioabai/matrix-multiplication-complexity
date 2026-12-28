import MatrixComplexityLean.RidgePuiseux
import MatrixComplexityLean.RidgeRectangularPrediction

/-! # Transporting matrix expressions through functions and residue maps -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]


variable {F : Type} [Field F]

structure Bridge (X F K : Type) [Field F] [Field K] where
  holds : (X → F) → K → Prop
  safe : (X → F) → K → Prop
  int : ∀ a : ℤ, holds (fun _ => a) (a:K)
  add : ∀ {x y u v}, holds x u → holds y v → holds (fun i => x i + y i) (u+v)
  mul : ∀ {x y u v}, holds x u → holds y v → holds (fun i => x i * y i) (u*v)
  inv : ∀ {x u}, holds x u → safe x u → holds (fun i => (x i)⁻¹) u⁻¹

namespace Bridge

variable {R : Bridge X F K}

theorem zero (R : Bridge X F K) : R.holds (fun _ => 0) 0 := by simpa using R.int 0
theorem one (R : Bridge X F K) : R.holds (fun _ => 1) 1 := by simpa using R.int 1

theorem sum {f : X → I → F} {g : I → K} (s : Finset I)
    (h : ∀ j ∈ s, R.holds (fun x => f x j) (g j)) :
    R.holds (fun x => ∑ i ∈ s, f x i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using R.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact R.add (h _ (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem prod {f : X → I → F} {g : I → K} (s : Finset I)
    (h : ∀ j ∈ s, R.holds (fun x => f x j) (g j)) :
    R.holds (fun x => ∏ i ∈ s, f x i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using R.one
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact R.mul (h _ (by simp)) (ih fun j hj => h j (by simp [hj]))

def Mat (R : Bridge X F K) (A : X → Matrix I J F) (B : Matrix I J K) : Prop :=
  ∀ i j, R.holds (fun x => A x i j) (B i j)

theorem Mat.transpose {A : X → Matrix I J F} {B : Matrix I J K}
    (h : R.Mat A B) : R.Mat (fun x => (A x)ᵀ) Bᵀ := fun i j => h j i

theorem Mat.mul [Fintype J] {A : X → Matrix I J F} {B : Matrix I J K}
    {C : X → Matrix J L F} {D : Matrix J L K} (h : R.Mat A B) (k : R.Mat C D) :
    R.Mat (fun x => A x * C x) (B * D) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact sum _ fun a _ => R.mul (h i a) (k a j)

theorem Mat.add {A C : X → Matrix I J F} {B D : Matrix I J K}
    (h : R.Mat A B) (k : R.Mat C D) : R.Mat (fun x => A x + C x) (B + D) :=
  fun i j => R.add (h i j) (k i j)

variable [Fintype I] [DecidableEq I] {A : X → Matrix I I F} {B : Matrix I I K}

theorem mat_one (R : Bridge X F K) : R.Mat (fun _ => (1 : Matrix I I F)) (1 : Matrix I I K) := by
  intro i j
  by_cases h : i = j
  · simpa [Matrix.one_apply,h] using R.one
  · simpa [Matrix.one_apply,h] using R.zero

theorem Mat.det (h : R.Mat A B) : R.holds (fun x => (A x).det) B.det := by
  simp only [Matrix.det_apply']
  apply sum
  intro σ _
  apply R.mul (R.int _)
  exact prod _ (fun i _ => h (σ i) i)

theorem Mat.adj (h : R.Mat A B) : R.Mat (fun x => (A x).adjugate) B.adjugate := by
  intro i j
  simp only [Matrix.adjugate_apply]
  apply Mat.det
  intro a b
  by_cases hj : a = j
  · subst a
    by_cases hi : b = i
    · simpa [Matrix.updateRow_self,hi] using R.one
    · simpa [Matrix.updateRow_self,Pi.single_apply,hi] using R.zero
  · simpa [Matrix.updateRow_ne hj] using h a b

theorem Mat.inv (h : R.Mat A B) (hs : R.safe (fun x => (A x).det) B.det) :
    R.Mat (fun x => (A x)⁻¹) B⁻¹ := by
  intro i j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact R.mul (R.inv h.det hs) (h.adj i j)

end Bridge

def chartBridge [Fintype X] [Algebra ℝ K] {U : Set (Data X)} (A : Chart U K)
    (hu : U.Nonempty) : Bridge (Data X) ℝ K where
  holds f x := On U f ∧ A.val f = x
  safe f _ := ∀ x ∈ U, f x ≠ 0
  int a := ⟨on_const _,by rw [A.const,map_intCast]⟩
  add := by
    rintro _ _ _ _ ⟨h,rfl⟩ ⟨k,rfl⟩
    exact ⟨h.add k,A.add h k⟩
  mul := by
    rintro _ _ _ _ ⟨h,rfl⟩ ⟨k,rfl⟩
    exact ⟨h.mul k,A.mul h k⟩
  inv := by
    rintro f _ ⟨h,rfl⟩ hn
    refine ⟨fun x hx => (h x hx).inv (hn x hx),?_⟩
    simp only [← one_div]
    rw [A.div (on_const _) h hn hu,A.const,map_one]

def Place.bridge [Algebra ℂ K] (M : Place K) : Bridge Unit K K where
  holds f x := M.At (f ()) x
  safe _ x := IsUnit x
  int a := by simpa using M.scalar (a:ℂ)
  add h k := M.plus h k
  mul h k := M.times h k
  inv h hn := M.recip h (IsUnit.ne_zero hn)

def subBridge (C : Subfield K) : Bridge Unit K K where
  holds _ x := x ∈ C
  safe _ _ := True
  int a := C.intCast_mem _
  add h k := C.add_mem h k
  mul h k := C.mul_mem h k
  inv h _ := C.inv_mem h

end MatrixComplexity.RidgePrediction
