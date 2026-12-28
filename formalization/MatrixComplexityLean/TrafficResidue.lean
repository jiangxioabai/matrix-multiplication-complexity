import MatrixComplexityLean.TrafficProducts
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Data.ZMod.Basic

/-! # Finite residue fields for finite sets of real coefficients -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

open scoped Pointwise

theorem integers_jacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases hp : P = ⊥
  · subst P
    refine eq_bot_iff.mpr fun x hx => ?_
    have h := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx 3)
    rw [Ideal.mem_bot]
    omega
  · haveI : P.IsMaximal := IsPrime.to_maximal_ideal hp
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem field_finite (K : Type) [Field K] [Algebra.FiniteType ℤ K] : Finite K := by
  haveI := integers_jacobson
  haveI := finite_of_finite_type_of_isJacobsonRing ℤ K
  obtain ⟨p,hp⟩ := CharP.exists K
  haveI : NeZero p := by
    constructor
    intro h
    subst p
    haveI := CharP.charP_to_charZero K
    exact Int.not_isField (isField_of_isIntegral_of_isField
      (algebraMap ℤ K).injective_int (Field.toIsField K))
  letI : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
  haveI := Module.Finite.of_restrictScalars_finite ℤ (ZMod p) K
  exact Module.finite_of_finite (ZMod p)

abbrev ringOf (S : Finset ℝ) := Algebra.adjoin ℤ (↑S : Set ℝ)

theorem reduction (S : Finset ℝ) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nonempty (ringOf S →+* K) := by
  haveI : Algebra.FiniteType ℤ (ringOf S) := Algebra.FiniteType.adjoin_of_finite S.finite_toSet
  obtain ⟨I,hI⟩ := Ideal.exists_maximal (ringOf S)
  letI := Ideal.Quotient.field I
  haveI hF : Algebra.FiniteType ℤ ((ringOf S) ⧸ I) := Algebra.FiniteType.trans
    (S:=ringOf S) inferInstance inferInstance
  exact ⟨(ringOf S) ⧸ I,Ideal.Quotient.field I,@field_finite _ _ hF,⟨Ideal.Quotient.mk I⟩⟩

def project [Field K] {S : Finset ℝ} (ρ : ringOf S →+* K) (x : ℝ) :=
  if h : x ∈ ringOf S then ρ ⟨x,h⟩ else 0

theorem represents [Field K] {S : Finset ℝ} (ρ : ringOf S →+* K)
    {x : ℝ} (hx : x ∈ ringOf S) : project ρ x = ρ ⟨x,hx⟩ := dif_pos hx

@[simp] theorem project_zero [Field K] {S : Finset ℝ} (ρ : ringOf S →+* K) :
    project ρ 0 = 0 := (represents ρ (zero_mem _)).trans (map_zero ρ)
@[simp] theorem project_one [Field K] {S : Finset ℝ} (ρ : ringOf S →+* K) :
    project ρ 1 = 1 := (represents ρ (one_mem _)).trans (map_one ρ)

end MatrixComplexity.Communication
