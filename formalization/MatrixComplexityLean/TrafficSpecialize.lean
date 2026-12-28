import MatrixComplexityLean.TrafficResidue

/-! # Reduction of a finite decomposition, preserving every core dimension -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {c G : ℕ} {S : Finset ℝ} [Field K] {F W : Data (I × J × X)}

theorem proj_add (ρ : ringOf S →+* K) {x y : ℝ} (hx : x ∈ ringOf S)
    (hy : y ∈ ringOf S) : project ρ (x+y) = project ρ x + project ρ y := by
  rw [represents ρ (add_mem hx hy),represents ρ hx,represents ρ hy,← map_add]
  rfl

theorem proj_mul (ρ : ringOf S →+* K) {x y : ℝ} (hx : x ∈ ringOf S)
    (hy : y ∈ ringOf S) : project ρ (x*y) = project ρ x * project ρ y := by
  rw [represents ρ (mul_mem hx hy),represents ρ hx,represents ρ hy,← map_mul]
  rfl

theorem proj_sum [Fintype I] (ρ : ringOf S →+* K) (p : I → ℝ) (hp : ∀ i, p i ∈ ringOf S) :
    project ρ (∑ i, p i) = ∑ i, project ρ (p i) := by
  rw [represents ρ (sum_mem (fun i _ => hp i))]
  simp_rw [fun i => represents ρ (hp i)]
  rw [← map_sum]
  congr 1
  ext
  simp

theorem contains [Fintype I] (f : Data I) :
    ∀ᶠ S : Finset ℝ in atTop, ∀ i, f i ∈ ringOf S := by
  filter_upwards [eventually_ge_atTop (Finset.univ.image f)] with S hS i
  exact Algebra.subset_adjoin (show f i ∈ S from hS (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

inductive SumOfCores (K : Type) [Field K] (a b c : ℕ) : (I × J × X → K) → ℕ → Prop
  | zero : SumOfCores K a b c 0 0
  | one {f : I × J × X → K} {i j k : ℕ}
      (x : Fin i → I → K) (y : Fin j → J → K) (z : Fin k → X → K)
      (d : Fin i × Fin j × Fin k → K) (hi : i ≤ a) (hj : j ≤ b) (hk : k ≤ c)
      (he : ∀ e, f e = ∑ l, d l*x l.1 e.1*y l.2.1 e.2.1*z l.2.2 e.2.2) :
      SumOfCores K a b c f 1
  | add {f g : I × J × X → K} {s t : ℕ} (h : SumOfCores K a b c f s)
      (g' : SumOfCores K a b c g t) : SumOfCores K a b c (f+g) (s+t)

variable [Fintype I] [Fintype J] [Fintype X]

theorem Cover.residue (h : Cover a b c F p) :
    ∀ᶠ S : Finset ℝ in atTop, ∀ (K : Type) [Field K] (ρ : ringOf S →+* K),
      SumOfCores K a b c (project ρ ∘ F) p := by
  induction h with
  | zero =>
    filter_upwards with S K _ ρ
    rw [show project ρ ∘ (0 : Data (I × J × X)) = 0 by funext i;simp]
    exact .zero
  | @add f g s t _ _ ih jh =>
    filter_upwards [ih,jh,contains f,contains g] with S hf hg ha hb K _ ρ
    rw [show project ρ ∘ (f+g) = project ρ ∘ f + project ρ ∘ g from
      funext fun e => proj_add _ (ha e) (hb e)]
    exact .add (hf K ρ) (hg K ρ)
  | @one f h =>
    obtain ⟨i,j,k,x,y,z,d,hi,hj,hk,he⟩ := h.core
    filter_upwards [contains (Function.uncurry x),contains (Function.uncurry y),
      contains (Function.uncurry z),contains d] with S hx hy hz hd K _ ρ
    refine .one (fun i e => project ρ (x i e)) (fun j e => project ρ (y j e))
      (fun k e => project ρ (z k e)) (project ρ ∘ d) hi hj hk ?_
    intro e
    rw [Function.comp_apply,he,proj_sum ρ (fun l => d l * x l.1 e.1 * y l.2.1 e.2.1 * z l.2.2 e.2.2) (fun l =>
      mul_mem (mul_mem (mul_mem (hd l) (hx (l.1,e.1))) (hy (l.2.1,e.2.1))) (hz (l.2.2,e.2.2)))]
    refine Finset.sum_congr rfl fun l _ => ?_
    have a : x l.1 e.1 ∈ ringOf S := hx (l.1,e.1)
    have b : y l.2.1 e.2.1 ∈ ringOf S := hy (l.2.1,e.2.1)
    have c : z l.2.2 e.2.2 ∈ ringOf S := hz (l.2.2,e.2.2)
    rw [proj_mul _ (mul_mem (mul_mem (hd l) a) b) c,proj_mul _ (mul_mem (hd l) a) b,
      proj_mul _ (hd l) a];rfl

theorem specialize (h : Cover a b c (bundle ℝ G u v w) p) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), SumOfCores K a b c (bundle K G u v w) p := by
  obtain ⟨S,hs⟩ := h.residue.exists
  obtain ⟨K,hK,hf,⟨ρ⟩⟩ := reduction S
  refine ⟨K,hK,hf,?_⟩
  rw [show bundle K G u v w = project ρ ∘ bundle ℝ G u v w by
    funext e; simp [bundle,apply_ite (project ρ)]]
  exact hs K ρ

end MatrixComplexity.Communication
