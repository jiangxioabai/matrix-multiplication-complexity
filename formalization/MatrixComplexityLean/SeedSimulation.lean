import MatrixComplexityLean.SeedForward

/-! # Transporting execution, tangents and gradients between interpretations -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X]

variable [Field F] {o : Alphabet F} {O : Alphabet K} {σ : F →+* K}
  {H : (Y → F) → K → Prop} {a b : Y → F} {u v : K}

structure Simulation (σ : F →+* K) (o : Alphabet F) (O : Alphabet K)
    (H : (Y → F) → K → Prop) : Prop where
  const : ∀ a, H (fun _ => a) (σ a)
  add : ∀ {a b u v}, H a u → H b v → H (fun y => a y + b y) (u+v)
  mul : ∀ {a b u v}, H a u → H b v → H (fun y => a y * b y) (u*v)
  neg : ∀ {a u}, H a u → H (fun y => -a y) (-u)
  inv : ∀ {a u}, H a u → H (fun y => (a y)⁻¹) u⁻¹
  exp : ∀ {a u}, H a u → H (fun y => o.exponential (a y)) (O.exponential u)
  log : ∀ {a u}, H a u → H (fun y => o.logarithm (a y)) (O.logarithm u)

namespace Simulation

variable (h : Simulation σ o O H)
include h
theorem sub (ha : H a u) (hb : H b v) : H (fun y => a y - b y) (u-v) := by
  simpa only [sub_eq_add_neg] using h.add ha (h.neg hb)

theorem div (ha : H a u) (hb : H b v) : H (fun y => a y / b y) (u/v) := by
  simpa only [div_eq_mul_inv] using h.mul ha (h.inv hb)

theorem sum (s : Finset I) {f : I → Y → F} {g : I → K} (hf : ∀ i, H (f i) (g i)) :
    H (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using h.const 0
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using h.add (hf i) ih

theorem lin (r : Row F I) {x : Y → I → F} {z : I → K}
    (hx : ∀ i, r.wt i ≠ 0 → H (fun y => x y i) (z i)) :
    H (fun y => r.lin (RingHom.id F) (x y)) (r.lin σ z) := by
  change H (fun y => ∑ i, r.wt i * x y i) (∑ i, σ (r.wt i) * z i)
  refine h.sum Finset.univ (g:=fun i => σ (r.wt i)*z i) (f := fun i y => r.wt i * x y i) ?_
  intro i
  by_cases e : r.wt i = 0
  · simpa [e] using h.const 0
  exact h.mul (h.const _) (hx i e)

theorem app (r : Row F I) {x : Y → I → F} {z : I → K}
    (hx : ∀ i, r.wt i ≠ 0 → H (fun y => x y i) (z i)) :
    H (fun y => r.app (RingHom.id F) (x y)) (r.app σ z) :=
  h.add (h.const _) (h.lin r hx)

theorem act (g : Op) (ha : H a u) (hb : H b v) :
    H (fun y => g.act o (a y) (b y)) (g.act O u v) := by
  cases g
  · exact h.mul ha hb
  · exact h.div ha hb
  · exact h.exp ha
  · exact h.log ha

open Straight

theorem rate (g : Op) {c f k : Y → F} {w s t : K} (ha : H a u) (hb : H b v)
    (hc : H c w) (hf : H f s) (hk : H k t) :
    H (fun y => Straight.rate (a y) (b y) (c y) (f y) (k y) g)
      (Straight.rate u v w s t g) := by
  cases g
  · exact h.add (h.mul hf hb) (h.mul ha hk)
  · exact h.div (h.sub hf (h.mul hc hk)) hb
  · exact h.mul hc hf
  · exact h.div hf ha

end Simulation

end MatrixComplexity.LimitedRandomness
