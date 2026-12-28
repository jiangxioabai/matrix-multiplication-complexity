import MatrixComplexityLean.RidgeCombination
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # The independent iterated Puiseux series input and change of generic point -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

variable [Algebra ℝ K] [Algebra ℂ K] {r : ℕ} {B : Type}

/-!
Use one Puiseux field at each level, in the order δ, t₀, ..., tᵣ₋₁, η,
over an algebraically closed field containing ℂ and independent coefficients
u_b. Write z_b = δ u_b. The two places discard all positive orders, or
only the positive powers of η. The subfield core is the coefficient field
at level δ. The subrings of V retain series whose entire support has
nonnegative exponent in the indicated t-coordinate.

For a unit with leading exponent zero in this coordinate, normalization
by its initial monomial preserves nonnegative support. The geometric and
binomial expansions of the resulting 1 + infinitesimal preserve it too,
giving the inverse and root clauses. The d(w) are coefficient derivations
with d(u_b) = w_b/δ. Euler derivatives act on a monomial of exponent e
by multiplication by e/2. These descriptions give the log residue clauses
directly from the leading monomial. No tensor or circuit is part of this
input.
-/

structure Series (r : ℕ) (B K : Type) [Field K] [Algebra ℝ K] [Algebra ℂ K] where
  V : Filtered (Fin r) K
  M : Place K
  N : Place K
  core : Subfield K
  t : Fin r → K
  δ : K
  η : K
  z : B → K
  d : (B → K) → Diff K
  e : Fin r → Diff K
  ct : ∀ c, algebraMap ℂ K c ∈ core
  cz : ∀ b, z b ∈ core
  good : ∀ i, (core : Set K) ⊆ V.reg i
  t_good : ∀ i j, t i ∈ V.reg j
  t_other : ∀ i j, i ≠ j → (t i)⁻¹ ∈ V.reg j
  t_bad : ∀ i, (t i * t i)⁻¹ ∉ V.reg i
  en : η ≠ 0
  tn : ∀ i, t i ≠ 0
  dn : δ ≠ 0
  ηreg : ∀ i, η ∈ V.reg i
  ηinv : ∀ i, η⁻¹ ∈ V.reg i
  nz : ∀ b, M.At (z b) 0
  tiny : ∀ i, M.At (t i / δ) 0
  ratio : ∀ i j, i < j → M.At (t j / t i / δ) 0
  nη : N.At η 0
  nt : ∀ i, N.At (t i) (t i)
  nc : ∀ x ∈ core, N.At x x
  restrict : ∀ i {x y}, N.At x y → x ∈ V.reg i → y ∈ V.reg i
  dz : ∀ w b, d w (z b) = w b
  dc : ∀ w c, d w (algebraMap ℂ K c) = 0
  dt : ∀ w i, d w (t i) = 0
  dη : ∀ w, d w η = 0
  et : ∀ i j, e i (t j) = if i = j then t j / 2 else 0
  ec : ∀ i x, x ∈ core → e i x = 0
  eη : ∀ i, e i η = 0
  coeff : ∀ w, (∀ b, M.At (w b / δ) 0) → M.Small (d w)
  euler : ∀ i x, x ≠ 0 → M.At (e i x / x) (V.wt i x : K)

def Series.Flat (s : Series r B K) (x : K) : Prop :=
  x ∈ s.core ∧ ∀ w, s.d w x = 0

def Dual [DecidableEq X] {E : Type} [Field E] [Algebra ℝ E] (y : X → E) : Prop :=
  ∀ j, ∃ d : Diff E, ∀ i, d (y i) = if i = j then 1 else 0

/-- Steinitz extension in an arbitrarily large iterated Puiseux field.
Differential witnesses of separation express algebraic independence in
characteristic zero. Send the finite extra independent family into fresh
constants, extend the transcendence basis, then use algebraic closedness. -/
def Universal {E : Type} [Field E] [Algebra ℝ E] (s : Series r B K) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (b : X → E),
    (∀ p : MvPolynomial X ℝ, MvPolynomial.aeval b p = 0 → p = 0) →
    ∀ a : Set E, Separated b a → ∀ y : X → K, Dual y →
      ∃ σ : E →ₐ[ℝ] K, (∀ i, σ (b i) = y i) ∧ (∀ x ∈ a, s.Flat (σ x))

def IteratedPuiseux : Prop :=
  ∀ (E : Type) [Field E] [Algebra ℝ E] (r : ℕ) (B : Type) [Fintype B],
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra ℝ K) (_ : Algebra ℂ K)
      (s : Series r B K), Universal (E:=E) s

theorem inputs_independent {E : Type} [Field E] [Algebra ℝ E]
    [Fintype X] {U : Set (Data X)} {x₀ : Data X}
    (ho : IsOpen U) (hx : x₀ ∈ U) (A : Chart U E)
    (p : MvPolynomial X ℝ) (hp : MvPolynomial.aeval (inputs A) p = 0) : p = 0 := by
  have h (q : MvPolynomial X ℝ) :
      On U (fun x => MvPolynomial.eval x q) ∧
      A.val (fun x => MvPolynomial.eval x q) = MvPolynomial.aeval (inputs A) q := by
    apply q.induction_on
    · intro c
      simp only [MvPolynomial.eval_C,MvPolynomial.aeval_C,A.const]
      exact ⟨on_const _,trivial⟩
    · intro _ _ a b
      simp only [map_add,A.add a.1 b.1,a.2,b.2]
      exact ⟨a.1.add b.1,trivial⟩
    · intro _ i a
      simp only [map_mul,MvPolynomial.eval_X,MvPolynomial.aeval_X,A.mul a.1 (on_input i),a.2]
      exact ⟨a.1.mul (on_input i),rfl⟩
  have he := (A.eq_iff (h p).1 (on_const 0)).mp (by rw [(h p).2,hp,A.const,map_zero])
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  have hinfinite (j : X) : (Metric.ball (x₀ j) r : Set ℝ).Infinite := by
    rw [Real.ball_eq_Ioo]
    exact Set.Ioo_infinite ((sub_lt_self _ hr).trans (lt_add_of_pos_right _ hr))
  refine MvPolynomial.funext_set (fun j => Metric.ball (x₀ j) r) hinfinite ?_
  intro y hy
  rw [map_zero]
  exact he (hball (by rwa [ball_pi x₀ hr]))

end MatrixComplexity.RidgePrediction
