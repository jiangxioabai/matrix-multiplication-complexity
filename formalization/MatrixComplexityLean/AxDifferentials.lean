import MatrixComplexityLean.VerificationPathAnalyticity
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Rat

/-!
# Logarithmic differentials of real analytic functions

We state the independent functional transcendence input in its dual
differential form. On the fraction field of analytic functions, the
forms d(exp f)/exp f - df for a rationally independent family modulo
constants are independent over the field. Coordinate differentials can
be added to them, by testing against the ordinary partial derivatives.
Equivalently a derivation fixing the coordinates can have arbitrarily
prescribed values on these forms. This is the independence step in
Ax (1971), On Schanuel's conjectures, Theorem 3. The input concerns
analytic functions alone and mentions no computational model.

Here we prove that the prescription extends to a *dependent* collection
whenever it is given by a rational linear functional. We use extension
by zero off the open set only to express equality of restrictions.
-/

noncomputable section

namespace MatrixComplexity.Functional

open Set Module

abbrev Scalar (X : Type) := (X → ℝ) → ℝ

variable {X : Type} [Fintype X] {U : Set (X → ℝ)} {x₀ : X → ℝ}
  {f g : Scalar X} {K : Type} [Field K] [Algebra ℝ K]

abbrev On (U : Set (X → ℝ)) (f : Scalar X) := AnalyticOnNhd ℝ f U

def shift (U : Set (X → ℝ)) (x₀ : X → ℝ) (f : Scalar X) : Scalar X :=
  U.indicator fun x => f x - f x₀

theorem shift_apply (hx : x₀ ∈ U) (x : X → ℝ) (f : Scalar X) :
    shift U x f x₀ = f x₀ - f x := indicator_of_mem hx _

theorem shift_out {x : X → ℝ} (hx : x ∉ U) (f : Scalar X) :
    shift U x₀ f x = 0 := indicator_of_notMem hx _

theorem shift_sub (U : Set (X → ℝ)) (x₀ : X → ℝ) (f g : Scalar X) :
    shift U x₀ (fun x => f x - g x) = shift U x₀ f - shift U x₀ g := by
  funext x
  by_cases h : x ∈ U
  · simp only [Pi.sub_apply,shift_apply h]; ring
  · simp [shift,indicator_of_notMem h]

theorem on_const (c : ℝ) : On U (fun _ => c) := fun _ _ => analyticAt_const

theorem on_input (i : X) : On U (fun x => x i) :=
  fun x _ => (ContinuousLinearMap.proj (R:=ℝ) i).analyticAt x

theorem on_exp (h : On U f) : On U (fun x => Real.exp (f x)) :=
  fun x hx => analyticAt_rexp.comp (h x hx)

/-- A faithful representation in a field of meromorphic functions.
Only the analytic subring is needed for the identities below. -/
structure Chart (U : Set (X → ℝ)) (K : Type) [Field K] [Algebra ℝ K] where
  val : Scalar X → K
  const : ∀ a, val (fun _ => a) = algebraMap ℝ K a
  eq_iff : ∀ {f g}, On U f → On U g → (val f = val g ↔ EqOn f g U)
  add : ∀ {f g}, On U f → On U g → val (fun x => f x + g x) = val f + val g
  mul : ∀ {f g}, On U f → On U g → val (fun x => f x * g x) = val f * val g

namespace Chart

variable (A : Chart U K)

theorem ne (hf : On U f) (hp : ∀ x ∈ U, f x ≠ 0) (hU : U.Nonempty) : A.val f ≠ 0 := by
  obtain ⟨x,hx⟩ := hU
  intro h
  exact hp x hx (((A.eq_iff hf (on_const 0)).mp (by rw [h,A.const,map_zero])) hx)

theorem sub (hf : On U f) (hg : On U g) :
    A.val (fun x => f x - g x) = A.val f - A.val g := by
  apply eq_sub_iff_add_eq.mpr
  have h : On U (fun x => f x - g x) := hf.sub hg
  rw [← A.add h hg]
  exact (A.eq_iff (h.add hg) hf).mpr fun x _ => sub_add_cancel _ _

theorem div (hf : On U f) (hg : On U g) (hn : ∀ x ∈ U, g x ≠ 0) (hu : U.Nonempty) :
    A.val (fun x => f x / g x) = A.val f / A.val g := by
  apply (eq_div_iff (A.ne hg hn hu)).mpr
  have h := hf.div hg hn
  rw [← A.mul h hg]
  exact (A.eq_iff (h.mul hg) hf).mpr fun x hx => div_mul_cancel₀ _ (hn x hx)

def defect (D : Derivation ℝ K K) (f : Scalar X) :=
  D (A.val (fun x => Real.exp (f x))) / A.val (fun x => Real.exp (f x)) - D (A.val f)

theorem defect_const (D : Derivation ℝ K K) (c : ℝ) : A.defect D (fun _ => c) = 0 := by
  simp [defect,A.const,D.map_algebraMap]

theorem defect_add (hU : U.Nonempty) (D : Derivation ℝ K K) (hf : On U f) (hg : On U g) :
    A.defect D (fun x => f x + g x) = A.defect D f + A.defect D g := by
  have h₁ := A.ne (on_exp hf) (fun x _ => (Real.exp_pos _).ne') hU
  have h₂ := A.ne (on_exp hg) (fun x _ => (Real.exp_pos _).ne') hU
  unfold defect
  simp only [Real.exp_add,A.mul (on_exp hf) (on_exp hg),A.add hf hg,D.leibniz,
    D.map_add,smul_eq_mul]
  field_simp
  <;> ring

theorem defect_congr (D : Derivation ℝ K K) (hf : On U f) (hg : On U g) (h : EqOn f g U) :
    A.defect D f = A.defect D g := by
  unfold defect
  rw [(A.eq_iff hf hg).mpr h,(A.eq_iff (on_exp hf) (on_exp hg)).mpr
    (fun x hx => congrArg Real.exp (h hx))]

end Chart

/-- Dual form of the independent logarithmic differential theorem.
Only a rationally independent family modulo constants is allowed. -/
def AxLogDifferentials : Prop :=
  ∀ (X : Type) [Fintype X] (U : Set (X → ℝ)) (x₀ : X → ℝ),
    IsOpen U → IsPreconnected U → x₀ ∈ U →
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℝ K) (A : Chart U K),
      ∀ (I : Type) (h : I → Scalar X), (∀ i, On U (h i)) →
        LinearIndependent ℚ (fun i => shift U x₀ (h i)) →
        ∀ y : I → K, ∃ D : Derivation ℝ K K, (∀ i, D (A.val (fun x => x i)) = 0) ∧
          ∀ i, A.defect D (h i) = y i

def centeredSpace (U : Set (X → ℝ)) (x₀ : X → ℝ) : Submodule ℚ (Scalar X) where
  carrier := {f | On U f ∧ f x₀ = 0 ∧ ∀ x ∉ U, f x = 0}
  zero_mem' := ⟨on_const _,rfl,fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf,hf₀,hf'⟩ ⟨hg,hg₀,hg'⟩
    exact ⟨hf.add hg,by simp [hf₀,hg₀],fun x hx => by simp [hf' x hx,hg' x hx]⟩
  smul_mem' := by
    rintro q f ⟨hf,hf₀,hf'⟩
    refine ⟨?_,by simp [hf₀],fun x hx => by simp [hf' x hx]⟩
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    exact hf.const_smul

theorem shift_mem (ho : IsOpen U) (hx : x₀ ∈ U) (hf : On U f) :
    shift U x₀ f ∈ centeredSpace U x₀ := by
  refine ⟨?_,by rw [shift_apply hx,sub_self],fun x h => shift_out h _⟩
  exact AnalyticOnNhd.congr ho (hf.sub (on_const (f x₀))) (fun x h => (shift_apply h x₀ f).symm)

theorem shift_id (hx : x₀ ∈ U) (v : centeredSpace U x₀) :
    shift U x₀ v = (v : Scalar X) := by
  funext x
  by_cases h : x ∈ U
  · rw [shift_apply h,v.property.2.1,sub_zero]
  · rw [shift_out h,v.property.2.2 x h]

theorem AxLogDifferentials.prescribe (ax : AxLogDifferentials) (ho : IsOpen U)
    (hc : IsPreconnected U) (hx : x₀ ∈ U) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℝ K) (A : Chart U K),
      ∀ θ : Scalar X →ₗ[ℚ] ℝ, ∃ D : Derivation ℝ K K,
        (∀ i, D (A.val (fun x => x i)) = 0) ∧
        ∀ f, On U f → A.defect D f = algebraMap ℝ K (θ (shift U x₀ f)) := by
  obtain ⟨F,hF,hR,A,hA⟩ := ax X U x₀ ho hc hx
  letI : CharZero F := ⟨fun m n h => by
    apply (Nat.cast_injective (R:=ℝ))
    exact (algebraMap ℝ F).injective (by simpa using h)⟩
  let S := centeredSpace U x₀
  let B := Basis.ofVectorSpace ℚ S
  let h := S.subtype ∘ B
  have hli : LinearIndependent ℚ (fun i => shift U x₀ (h i)) := by
    rw [show (fun i => shift U x₀ (h i)) = h from funext fun _ => shift_id hx _]
    exact B.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  refine ⟨F,hF,hR,A,?_⟩
  intro θ
  obtain ⟨D,hD,hd⟩ := hA _ h (fun i => (B i).property.1) hli (fun i => algebraMap ℝ F (θ (h i)))
  let δ : S →+ F :=
    { toFun := fun v => A.defect D v
      map_zero' := A.defect_const D 0
      map_add' := fun v w => A.defect_add ⟨_,hx⟩ D v.property.1 w.property.1 }
  let ρ : S →+ F := (algebraMap ℝ F).toAddMonoidHom.comp
    ((θ.comp S.subtype).toAddMonoidHom)
  let L : S →ₗ[ℚ] F := { δ with map_smul' := fun q v => map_rat_smul δ q v }
  let R : S →ₗ[ℚ] F := { ρ with map_smul' := fun q v => map_rat_smul ρ q v }
  have he : L = R := B.ext hd
  refine ⟨D,hD,?_⟩
  intro g hg
  let v : S := ⟨_,shift_mem ho hx hg⟩
  have hδ : A.defect D v = algebraMap ℝ F (θ (shift U x₀ g)) := DFunLike.congr_fun he v
  rw [← hδ]
  have hv := v.property.1
  have hh := A.defect_congr D hg (hv.add (on_const (g x₀)))
    (fun x hx' => by change g x = shift U x₀ g x + g x₀; rw [shift_apply hx',sub_add_cancel])
  exact hh.trans ((A.defect_add ⟨_,hx⟩ D hv (on_const (g x₀))).trans
    (by rw [A.defect_const,add_zero]))

end MatrixComplexity.Functional
