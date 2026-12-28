import MatrixComplexityLean.AxDifferentials
import Mathlib.Analysis.Analytic.Uniqueness

/-! # The integral domain of analytic functions on a connected open set -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open Set Filter
open scoped Topology Classical
variable {X : Type} [Fintype X] {U : Set (X → ℝ)} {x₀ : X → ℝ} {f g : Scalar X}

def ringOn (U : Set (X → ℝ)) : Subalgebra ℝ (U → ℝ) where
  carrier := {h | ∃ f, On U f ∧ ∀ x : U, f x = h x}
  zero_mem' := ⟨_,on_const 0,fun _ => rfl⟩
  one_mem' := ⟨_,on_const 1,fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨f,hf,ha⟩ ⟨g,hg,hb⟩
    exact ⟨_,hf.add hg,fun x => congrArg₂ (· + ·) (ha x) (hb x)⟩
  mul_mem' := by
    rintro a b ⟨f,hf,ha⟩ ⟨g,hg,hb⟩
    exact ⟨_,hf.mul hg,fun x => congrArg₂ (· * ·) (ha x) (hb x)⟩
  algebraMap_mem' a := ⟨_,on_const a,fun _ => rfl⟩

abbrev Functions (U : Set (X → ℝ)) := ↥(ringOn U)

def rep (v : Functions U) : Scalar X := v.property.choose

theorem regular (v : Functions U) : On U (rep v) := v.property.choose_spec.1

theorem rep_eq (v : Functions U) (x : U) : rep v x = v.val x := v.property.choose_spec.2 x

def restrict (U : Set (X → ℝ)) (f : Scalar X) : Functions U :=
  if h : On U f then ⟨fun x => f x, f,h,fun _ => rfl⟩ else 0

theorem restrict_eval (hf : On U f) (x : U) : (restrict U f).val x = f x := by
  unfold restrict
  rw [dif_pos hf]

theorem restrict_eq (hf : On U f) (hg : On U g) :
    restrict U f = restrict U g ↔ EqOn f g U := by
  constructor
  · intro h x hx
    have he := congrArg (fun v : Functions U => v.val ⟨x,hx⟩) h
    simpa only [restrict_eval hf,restrict_eval hg] using he
  intro h
  exact Subtype.ext (funext fun x => (restrict_eval hf x).trans
    ((h x.property).trans (restrict_eval hg x).symm))

theorem restrict_const (a : ℝ) : restrict U (fun _ => a) = algebraMap ℝ (Functions U) a :=
  Subtype.ext (funext fun x => restrict_eval (on_const a) x)

theorem restrict_add (hf : On U f) (hg : On U g) :
    restrict U (fun x => f x + g x) = restrict U f + restrict U g := by
  apply Subtype.ext
  funext x
  refine (restrict_eval (hf.add hg) x).trans ?_
  exact congrArg₂ (· + ·) (restrict_eval hf x).symm (restrict_eval hg x).symm

theorem restrict_mul (hf : On U f) (hg : On U g) :
    restrict U (fun x => f x * g x) = restrict U f * restrict U g := by
  apply Subtype.ext
  funext x
  rw [restrict_eval (hf.mul hg)]
  exact congrArg₂ (· * ·) (restrict_eval hf x).symm (restrict_eval hg x).symm

theorem restrict_rep (v : Functions U) : restrict U (rep v) = v :=
  Subtype.ext (funext fun x => (restrict_eval (regular v) x).trans (rep_eq v x))

theorem domain (ho : IsOpen U) (hc : IsPreconnected U) (hu : U.Nonempty) :
    IsDomain (Functions U) := by
  letI : Nonempty U := hu.to_subtype
  haveI : NoZeroDivisors (Functions U) := by
    constructor
    intro a b h
    by_cases e : ∀ x : U, a.val x = 0
    · exact Or.inl (Subtype.ext (funext e))
    push Not at e
    obtain ⟨x,hx⟩ := e
    have h₀ : rep a x ≠ 0 := (rep_eq a x).symm ▸ hx
    have hg : rep b =ᶠ[𝓝 x.val] (fun _ => 0) := by
      filter_upwards [ho.mem_nhds x.property,
        (regular a x x.property).continuousAt.eventually_ne h₀] with y hy hy'
      apply (mul_eq_zero.mp (show rep a y * rep b y = 0 from ?_)).resolve_left hy'
      rw [show rep a y = _ from rep_eq a ⟨y,hy⟩,show rep b y = _ from rep_eq b ⟨y,hy⟩]
      exact congrArg (fun z : Functions U => z.val ⟨y,hy⟩) h
    have h' := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (regular b) (on_const 0) hc x.property hg
    exact Or.inr (Subtype.ext (funext fun y => (rep_eq b y).symm.trans (h' y.property)))
  exact NoZeroDivisors.to_isDomain _

end MatrixComplexity.Functional.LogForms
