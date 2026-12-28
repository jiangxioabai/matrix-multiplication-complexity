import MatrixComplexityLean.HigherFlow

/-! # Homogeneous coordinates for simultaneous formal parameters -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


namespace Lifting
open PowerSeries
variable [Fintype I] [CharZero K]

/-- Homogeneous polynomials in real direction variables with coefficients in K.
A multivariate formal series is recorded by collecting each total degree on
the ray λ = t y, for every y. Only sums of monomials of that degree occur. -/
inductive Homog : ℕ → ((I → ℝ) → K) → Prop where
  | const (x : K) : Homog 0 (fun _ => x)
  | zero (n : ℕ) : Homog n (fun _ => 0)
  | add {n f g} : Homog n f → Homog n g → Homog n (fun y => f y + g y)
  | coord {n f} (i : I) : Homog n f →
      Homog (n+1) (fun y => algebraMap ℝ K (y i) * f y)

theorem Homog.scale {f : (I → ℝ) → K} (h : Homog n f) (a : K) :
    Homog n (fun y => f y * a) := by
  induction h with
  | zero n => simp only [zero_mul]; exact .zero n
  | const x => exact .const (x*a)
  | add _ _ ih jh => simp_rw [add_mul]; exact .add ih jh
  | coord i _ ih => simp_rw [mul_assoc]; exact .coord _ ih

theorem Homog.diff {f : (I → ℝ) → K} (h : Homog n f) (D : Derivation ℝ K K) :
    Homog n (fun y => D (f y)) := by
  induction h with
  | zero n => simp only [map_zero]; exact .zero n
  | const x => exact .const _
  | add _ _ ih jh => simp_rw [map_add]; exact .add ih jh
  | coord i _ ih =>
    simp only [D.leibniz,D.map_algebraMap,smul_zero,mul_zero,add_zero,smul_eq_mul]
    exact .coord _ ih

def direction (D : I → Derivation ℝ K K) (y : I → ℝ) :=
  ∑ i, algebraMap ℝ K (y i) • D i

theorem direction_act (D : I → Derivation ℝ K K) (y : I → ℝ) (x : K) :
    direction D y x = ∑ i, algebraMap ℝ K (y i) * D i x := by
  unfold direction
  have h : ∀ t : Finset I, (∑ i ∈ t, algebraMap ℝ K (y i) • D i) x =
      ∑ i ∈ t, algebraMap ℝ K (y i) * D i x := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih => simp only [Finset.sum_insert hi,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,ih]
  exact h _

theorem Homog.sum {f : I → (I → ℝ) → K} (h : ∀ i, Homog n (f i)) (t : Finset I)
    (hz : Homog n (fun _ : I → ℝ => (0:K))) :
    Homog n (fun y => ∑ i ∈ t, f i y) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hz
  | insert i t hi ih => simp_rw [Finset.sum_insert hi]; exact .add (h i) ih

def lift (D : I → Derivation ℝ K K) : K →+* ((I → ℝ) → K⟦X⟧) :=
  RingHom.pi fun y => flowHom (direction D y)

theorem lift_coeff (D : I → Derivation ℝ K K) (x : K) (n : ℕ) :
    Homog n (fun y => coeff n (lift D x y)) := by
  have h : ∀ k, Homog k (fun y => (direction D y)^[k] x) := by
    intro k
    induction k with
    | zero => exact .const _
    | succ k ih =>
      simp_rw [Function.iterate_succ_apply',direction_act]
      apply Homog.sum (f:=fun i y => algebraMap ℝ K (y i) * D i ((direction D y)^[k] x))
      · intro i
        exact .coord i (ih.diff (D i))
      · exact .zero _
  change Homog n (fun y => coeff n (flow (direction D y) x))
  simp_rw [coeff_flow,div_eq_mul_inv]
  exact (h n).scale _

end Lifting

end MatrixComplexity.TensorAttention
