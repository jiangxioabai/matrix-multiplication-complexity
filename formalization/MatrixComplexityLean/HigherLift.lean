import MatrixComplexityLean.LogFormsComplex
import MatrixComplexityLean.HigherComplexField
import MatrixComplexityLean.HigherHomogeneous

/-! # The simultaneous formal lifting theorem -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


namespace Lifting
open PowerSeries
variable [Fintype X] [Fintype I] {U : Set (X → ℝ)} {b : X → ℝ}

def linear (K : Type) [Field K] [Algebra ℝ K] (u y : I → ℝ) :=
  algebraMap ℝ K (∑ i, y i * u i)

theorem combine [CharZero K] (D : I → Derivation ℝ K K) (u y : I → ℝ) {g E : K}
    (h : ∀ i, D i E = E * (D i g + algebraMap ℝ K (u i))) :
    direction D y E = E * (direction D y g + linear K u y) := by
  rw [direction_act,direction_act,linear,map_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h,map_mul]
  ring

/-- Each degree is a homogeneous polynomial in all directions. Equations
(12) and (13) are required at every analytic pair in the field. The
specialization at a rational input gives (14). -/
structure Recurrences [CharZero K] (A : Chart U K) (ι : ℂ →ₐ[ℝ] K)
    (b : X → ℝ) (W : Submodule ℚ (Scalar X)) (θ : W →ₗ[ℚ] (I → ℝ))
    (F : IntermediateField ℝ K) (φ : F →+* ((I → ℝ) → PowerSeries F)) : Prop where
  inj : Function.Injective φ
  homogeneous : ∀ x n, Homog n (fun y => coeff n (φ x y))
  reduces : ∀ x y, constantCoeff (φ x y) = x
  fixed : ∀ (x : F), (x : K) ∈ base A ι → ∀ y, φ x y = C x
  gates : ∀ f, On U f → ∀ h : shift U b f ∈ W,
    ∀ (g E : F), (g:K) = A.val f → (E:K) = A.val (fun x => Real.exp (f x)) →
    ∀ y, let a := C (linear F (θ ⟨shift U b f,h⟩) y) * PowerSeries.X
         φ E y = C E * (exp F).subst (φ g y - C g + a) ∧
         φ g y = C g + logOf (φ E y * C E⁻¹) - a ∧
         ((g:K) ∈ base A ι → φ E y = C E * (exp F).subst a)

theorem simultaneous [CharZero K] {A : Chart U K} {ι : ℂ →ₐ[ℝ] K}
    (hb : b ∈ U) (W : Submodule ℚ (Scalar X)) (θ : W →ₗ[ℚ] (I → ℝ))
    (F : IntermediateField ℝ K) (D : I → Derivation ℝ F F)
    (hfix : ∀ i (x : F), (x:K) ∈ base A ι → D i x = 0)
    (hD : ∀ i f, On U f → ∀ h : shift U b f ∈ W, ∀ (g E : F),
      (g:K) = A.val f → (E:K) = A.val (fun x => Real.exp (f x)) →
        D i E = E * (D i g + algebraMap ℝ F (θ ⟨_,h⟩ i))) :
    Recurrences A ι b W θ F (lift D) := by
  have hF (x : F) (hx : (x:K) ∈ base A ι) (y : I → ℝ) :
      flow (direction D y) x = C x := by
    apply flow_fixed
    rw [direction_act]
    simp [fun i => hfix i x hx]
  refine ⟨(lift D).injective,lift_coeff D,fun x y => cc_flow (direction D y) x,hF,?_⟩
  intro f hf h g E hg hE y
  have hn : E ≠ 0 := fun he => A.ne (on_exp hf) (fun _ _ => (Real.exp_pos _).ne') ⟨_,hb⟩
    (by rw [← hE,he];rfl)
  let a := linear F (θ ⟨_,h⟩) y
  have ha : direction D y a = 0 := (direction D y).map_algebraMap _
  have hd := combine D (θ ⟨_,h⟩) y (fun i => hD i f hf h g E hg hE)
  have he := flow_exp _ hd ha
  refine ⟨he,flow_log (K:=↥F) _ hn hd ha,?_⟩
  intro hx
  rw [hF g hx,sub_self,zero_add] at he
  exact he

end Lifting
open Lifting

/-- The result holds for every intermediate field containing the base,
in particular the field generated over it by the gates. The classes
modulo constants are represented by their values centered at b. -/
theorem theorem_3_4 [Fintype X] [Fintype I] {U : Set (X → ℝ)} {b : X → ℝ}
    (ho : IsOpen U) (hc : IsPreconnected U) (hb : b ∈ U) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℝ K) (_ : CharZero K)
      (A : Chart U K) (ι : ℂ →ₐ[ℝ] K),
      ∀ (F : IntermediateField ℝ K), base A ι ≤ F →
      ∀ (W : Submodule ℚ (Scalar X)) (θ : W →ₗ[ℚ] (I → ℝ)),
        ∃ φ : F →+* ((I → ℝ) → PowerSeries F), Recurrences A ι b W θ F φ := by
  obtain ⟨G,hG,hR,A,ι,hA⟩ := Lifting.ComplexLogDifferentials.prescribe MatrixComplexity.Functional.LogForms.complex_independence ho hc hb
  letI h0 : CharZero G := ⟨fun m n h => by
    apply (Nat.cast_injective (R:=ℝ))
    exact (algebraMap ℝ G).injective (by simpa using h)⟩
  refine ⟨G,hG,hR,h0,A,ι,?_⟩
  intro F _ W θ
  obtain ⟨P,hP⟩ := W.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  let ψ := θ.comp P
  choose D ht hι hd using fun i : I => hA ((LinearMap.proj i).comp ψ)
  choose d hz hr using fun i => retract F (D i)
  refine ⟨lift d,simultaneous hb W θ F d (fun i x hx => hz i x (kill_base (D i) (hι i) (ht i) hx)) ?_⟩
  intro i f hf h g E hg hE
  apply hr
  have hp : P (shift U b f) = ⟨_,h⟩ := DFunLike.congr_fun hP (⟨_,h⟩ : W)
  have hn := A.ne (on_exp hf) (fun _ _ => (Real.exp_pos _).ne') ⟨_,hb⟩
  have he := hd i f hf
  change D i (A.val (fun x => Real.exp (f x))) / A.val (fun x => Real.exp (f x)) -
    D i (A.val f) = algebraMap ℝ G (θ (P (shift U b f)) i) at he
  rw [hp] at he
  rw [hg,hE,mul_comm,← div_eq_iff hn,add_comm]
  exact sub_eq_iff_eq_add.mp he

end MatrixComplexity.TensorAttention
