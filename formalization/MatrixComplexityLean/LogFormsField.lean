import MatrixComplexityLean.LogFormsMotion
import MatrixComplexityLean.LogFormsConstants
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # A chart in an algebraic closure of the meromorphic function field -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open Set Filter
open scoped Topology Classical
variable {X : Type} [Fintype X] {U : Set (X → ℝ)} {x₀ : X → ℝ} {f g : Scalar X}
variable (U) (K : Type) [Field K] [Algebra ℝ K] [Algebra (Functions U) K]
  [IsScalarTower ℝ (Functions U) K] [FaithfulSMul (Functions U) K]

def meromorphic : Chart U K where
  val f := algebraMap (Functions U) K (restrict U f)
  const a := by rw [restrict_const,← IsScalarTower.algebraMap_apply ℝ (Functions U) K]
  eq_iff hf hg := (FaithfulSMul.algebraMap_injective (Functions U) K).eq_iff.trans
    (restrict_eq hf hg)
  add hf hg := by rw [restrict_add hf hg,map_add]
  mul hf hg := by rw [restrict_mul hf hg,map_mul]

variable {U K}

def Compatible (A : Chart U K) (D : Derivation ℝ K K) :=
  ∀ (f : Scalar X), On U f →
    D (A.val (fun x => Real.exp (f x))) = A.val (fun x => Real.exp (f x)) * D (A.val f)

structure RegularChart (A : Chart U K) (x₀ : X → ℝ) : Prop where
  derivative : ∀ w : X → ℝ, ∃ D : Derivation ℝ K K,
    Compatible A D ∧ ∀ i, D (A.val (fun x => x i)) = algebraMap ℝ K (w i)
  moving : ∀ v : centeredSpace U x₀, v ≠ 0 → ∃ D : Derivation ℝ K K,
    Compatible A D ∧ D (A.val (fun x => Real.exp (v.val x))) ≠ 0

variable (K) [Algebra.FormallySmooth (Functions U) K]

theorem motion (ho : IsOpen U) (w : X → ℝ) :
    ∃ D : Derivation ℝ K K, Compatible (meromorphic U K) D ∧
      ∀ f, D ((meromorphic U K).val f) = algebraMap (Functions U) K (direction ho w (restrict U f)) := by
  obtain ⟨D,hD⟩ := extend K (direction ho w)
  have hd (r) : D (algebraMap ℝ K r) = 0 := by
    rw [IsScalarTower.algebraMap_apply ℝ (Functions U) K,hD]
    exact (congrArg (algebraMap (Functions U) K) (slope_const w ho r)).trans (map_zero _)
  refine ⟨over ℝ D hd,?_,fun f => hD (restrict _ f)⟩
  intro f hf
  change D (algebraMap (Functions U) K _) = _ * D (algebraMap (Functions U) K _)
  erw [hD,hD,exp_rule _ ho hf,map_mul]
  rfl

theorem regular_chart (ho : IsOpen U) (hc : IsPreconnected U) (hx : x₀ ∈ U) :
    RegularChart (meromorphic U K) x₀ := by
  constructor
  · intro w
    obtain ⟨D,hd,he⟩ := motion K ho w
    refine ⟨D,hd,fun i => ?_⟩
    rw [he,input,← IsScalarTower.algebraMap_apply ℝ (Functions U) K]
  intro v hv
  obtain ⟨w,hw⟩ := move_exp ho hc hx v hv
  obtain ⟨D,hd,he⟩ := motion K ho w
  refine ⟨D,hd,?_⟩
  rw [he]
  exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (Functions U) K)).mpr hw

end MatrixComplexity.Functional.LogForms
