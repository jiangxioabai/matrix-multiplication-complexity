import MatrixComplexityLean.HigherProjection
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-! # Complex constants and derivations on intermediate fields -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open Module

/-- The same logarithmic differential independence input, taken over complex
meromorphic functions, with complex constants fixed. -/
def ComplexLogDifferentials : Prop :=
  ∀ (X : Type) [Fintype X] (U : Set (X → ℝ)) (x₀ : X → ℝ),
    IsOpen U → IsPreconnected U → x₀ ∈ U →
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℝ K) (A : Chart U K) (ι : ℂ →ₐ[ℝ] K),
      ∀ (I : Type) (h : I → Scalar X), (∀ i, On U (h i)) →
        LinearIndependent ℚ (fun i => shift U x₀ (h i)) →
        ∀ y : I → K, ∃ D : Derivation ℝ K K, (∀ i, D (A.val (fun x => x i)) = 0) ∧
          (∀ z, D (ι z) = 0) ∧ ∀ i, A.defect D (h i) = y i

namespace Lifting

variable [Fintype X] {U : Set (X → ℝ)} {x₀ : X → ℝ}

theorem ComplexLogDifferentials.prescribe (ax : ComplexLogDifferentials) (ho : IsOpen U)
    (hc : IsPreconnected U) (hx : x₀ ∈ U) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℝ K) (A : Chart U K) (ι : ℂ →ₐ[ℝ] K),
      ∀ θ : Scalar X →ₗ[ℚ] ℝ, ∃ D : Derivation ℝ K K,
        (∀ i, D (A.val (fun x => x i)) = 0) ∧
        (∀ z, D (ι z) = 0) ∧ ∀ f, On U f → A.defect D f = algebraMap ℝ K (θ (shift U x₀ f)) := by
  obtain ⟨F,hF,hR,A,ι,hA⟩ := ax X U x₀ ho hc hx
  letI : CharZero F := ⟨fun m n h => by
    apply (Nat.cast_injective (R:=ℝ))
    exact (algebraMap ℝ F).injective (by simpa using h)⟩
  let S := centeredSpace U x₀
  let B := Basis.ofVectorSpace ℚ S
  let h := S.subtype ∘ B
  have hli : LinearIndependent ℚ (fun i => shift U x₀ (h i)) := by
    rw [show (fun i => shift U x₀ (h i)) = h from funext fun _ => shift_id hx _]
    exact B.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  refine ⟨F,hF,hR,A,ι,?_⟩
  intro θ
  obtain ⟨D,hD,hι,hd⟩ := hA _ h (fun i => (B i).property.1) hli (fun i => algebraMap ℝ F (θ (h i)))
  let δ : S →+ F :=
    { toFun := fun v => A.defect D v
      map_zero' := A.defect_const D 0
      map_add' := fun v w => A.defect_add ⟨_,hx⟩ D v.property.1 w.property.1 }
  let ρ : S →+ F := (algebraMap ℝ F).toAddMonoidHom.comp
    ((θ.comp S.subtype).toAddMonoidHom)
  let L : S →ₗ[ℚ] F := { δ with map_smul' := fun q v => map_rat_smul δ q v }
  let R : S →ₗ[ℚ] F := { ρ with map_smul' := fun q v => map_rat_smul ρ q v }
  have he : L = R := B.ext hd
  refine ⟨D,hD,hι,?_⟩
  intro g hg
  let v : S := ⟨_,shift_mem ho hx hg⟩
  have hδ : A.defect D v = algebraMap ℝ F (θ (shift U x₀ g)) := DFunLike.congr_fun he v
  rw [← hδ]
  have hv := v.property.1
  have hh := A.defect_congr D hg (hv.add (on_const (g x₀)))
    (fun x hx' => by change g x = shift U x₀ g x + g x₀; rw [shift_apply hx',sub_add_cancel])
  exact hh.trans ((A.defect_add ⟨_,hx⟩ D hv (on_const (g x₀))).trans
    (by rw [A.defect_const,add_zero]))

def base (A : Chart U K) (ι : ℂ →ₐ[ℝ] K) : IntermediateField ℝ K :=
  IntermediateField.adjoin ℝ
    (Set.range ι ∪ Set.range (fun i : X => A.val (fun x => x i)))

theorem kill_base {A : Chart U K} {ι : ℂ →ₐ[ℝ] K} (D : Derivation ℝ K K)
    (hc : ∀ z, D (ι z) = 0) (ht : ∀ i, D (A.val (fun x => x i)) = 0)
    {x : K} (hx : x ∈ base A ι) : D x = 0 := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨z,rfl⟩ | ⟨i,rfl⟩)
    · exact hc z
    · exact ht i
  | algebraMap x => exact D.map_algebraMap _
  | add x y _ _ hx hy => simp [hx,hy]
  | inv x _ hx => simp [D.leibniz_inv,hx]
  | mul x y _ _ hx hy => simp [D.leibniz,hx,hy]

/-- Retraction after differentiation preserves all prescribed defects
whose two arguments lie in the smaller field. -/
theorem retract (F : IntermediateField ℝ K) (D : Derivation ℝ K K) :
    ∃ d : Derivation ℝ F F, (∀ x : F, D x = 0 → d x = 0) ∧
      ∀ (x y : F) (a : ℝ), D y = (y : K) * (D x + algebraMap ℝ K a) →
        d y = y * (d x + algebraMap ℝ F a) := by
  let B := Algebra.linearMap F K
  obtain ⟨P,hP⟩ := B.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F K).injective)
  have hl (x : F) : P (x : K) = x := DFunLike.congr_fun hP x
  have hm (x : F) (y : K) : P ((x : K) * y) = x * P y := by
    change P (x • y) = _
    rw [map_smul,smul_eq_mul]
  let d := (P.restrictScalars ℝ).comp (D.toLinearMap.comp F.val.toLinearMap)
  have hd (x y : F) : d (x*y) = x • d y + y • d x := by
    change P (D ((x:K) * y)) = x • P (D y) + y • P (D x)
    rw [D.leibniz,smul_eq_mul,smul_eq_mul,map_add,hm,hm,smul_eq_mul,smul_eq_mul]
  refine ⟨Derivation.mk' d hd,?_,?_⟩
  · intro x hx
    change P (D x) = 0
    rw [hx,map_zero]
  · intro x y a h
    change P (D y) = y * (P (D x) + algebraMap ℝ F a)
    rw [h,hm,map_add]
    change y * (P (D x) + P ((algebraMap ℝ F a : F) : K)) = _
    rw [hl]

end Lifting

end MatrixComplexity.TensorAttention
