import MatrixComplexityLean.HigherGenerators

/-! # Lower bounds on the combined number of exponential and logarithm gates -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


variable {U : Set (Data (Input n d))} {x₀ : Data (Input n d)}
  {A : Chart U K} {D : Derivation ℝ K K} {θ : Scalar (Input n d) →ₗ[ℚ] ℝ}
  {mode : Kind}

def need (mode : Kind) (n : ℕ) :=
  match mode with
  | .strassen => 3*n^2+1-4*n
  | .tensor => n^3-n

theorem combined_lower [NeZero n] [NeZero d]
    (ho : IsOpen U) (hu : U.Nonempty) (h : TC U (attention mode) a) :
    need mode n ≤ a := by
  obtain ⟨V,hv,hvo,hc,x₀,hx⟩ := subdomain ho hu
  apply tc_lower_of_source ⟨x₀,hx⟩ _ (h.restrict hv)
  intro t P out hr he
  have hp (i) (p) : shift V x₀ (delta mode i p) ∈ traceSpace V x₀ P :=
    difference_mem hvo hc hx P hr out he i p (0,0)
  cases mode with
  | tensor =>
    rw [need,← tensor_card]
    exact trace_card P tensorGen (tensor_independent hvo hx) (fun j => hp _ _)
  | strassen =>
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m =>
      rw [need,← gen_card]
      exact trace_card P gen (gen_independent hvo hx) (gen_mem P hp)

theorem work_lower [NeZero n] [NeZero d]
    (ho : IsOpen U) (hu : U.Nonempty) (h : EAC U (attention mode) s) :
    need mode n ≤ s := by
  obtain ⟨c,hc,_,he⟩ := h
  exact combined_lower ho hu ⟨s,c,hc,(transCount_arithmetic _).trans hc,he⟩

theorem basic_lower [NeZero n] [NeZero d]
    (hn : 2 ≤ n) (ho : IsOpen U) (hu : U.Nonempty) (h : EAC U (attention mode) s) :
    n*n ≤ s := by
  apply le_trans _ (work_lower ho hu h)
  have hp := Nat.mul_le_mul_left n hn
  cases mode <;> simp only [need] <;> apply Nat.le_sub_of_add_le <;> nlinarith [Nat.mul_le_mul_left (n*n) hn]

theorem tensor_lower [NeZero n] [NeZero d]
    (ho : IsOpen U) (hu : U.Nonempty) (h : EAC U (attention .tensor) s) :
    n^3 - n ≤ s := work_lower ho hu h

end MatrixComplexity.TensorAttention
