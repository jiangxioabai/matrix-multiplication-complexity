import MatrixComplexityLean.HigherTrace
import MatrixComplexityLean.HigherTape

/-! # Independent infinitesimal twists and the tail trace identity -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}

open RidgePrediction DeltaRule

variable {U : Set (Data (Input (m+1) d))} {x₀ : Data (Input (m+1) d)}
  {A : Chart U K}

theorem fixed_gen {θ : Scalar (Input (m+1) d) →ₗ[ℚ] ℝ} {D : Diff K}
    (h : Variation A x₀ θ D) (p : Gens m) : Fixed A D (gen p) := by
  have hz (i : Fin (m+1)) (p : Pair (m+1)) : Fixed A D (delta .strassen i p) :=
    (stationary_score .strassen i p h.coord).sub (stationary_score .strassen i (0,0) h.coord)
  rcases p with a|b|c
  · simp only [gen,Sum.elim_inl,← delta_a]; exact hz _ _
  · simp only [gen,Sum.elim_inl,Sum.elim_inr,delta_b,← delta_a,← delta_c]
    exact ((hz _ _).sub (hz _ _)).sub (hz _ _)
  · simp only [gen,Sum.elim_inr,← delta_c]; exact hz _ _

def factor (A : Chart U K) (p : Gens m) := A.val (fun x => Real.exp (gen p x))

theorem factor_ne (hu : U.Nonempty) (A : Chart U K) (p : Gens m) : factor A p ≠ 0 :=
  A.ne (on_exp (gen_on p)) (fun _ _ => (Real.exp_pos _).ne') hu

theorem axes [NeZero d] (ho : IsOpen U) (hx : x₀ ∈ U) (ha : Variations A x₀) :
    ∃ D : Gens m → Diff K, (∀ p, Twist A x₀ (D p)) ∧
      ∀ p q, D p (factor A q) = if q = p then factor A q else 0 := by
  choose θ hθ using dual_test (gen_independent ho hx)
  choose D hD using fun p => ha (θ p)
  refine ⟨D,fun p => ⟨_,hD p⟩,fun p q => ?_⟩
  have h := (hD p).rule (gen q) (gen_on q)
  rw [Chart.defect,(fixed_gen (hD p) q).stationary,sub_zero] at h
  have hz := (div_eq_iff (factor_ne ⟨_,hx⟩ A q)).mp h
  rw [factor,hz,hθ]
  unfold factor
  split <;> simp

def tri (A : Chart U K) (i : Fin (m+1)) (j k : Fin m) :=
  factor A (.inl (i,j)) * factor A (.inr (.inl (j,k))) * factor A (.inr (.inr (i,k)))

theorem chart_trace (A : Chart U K) : A.val H = ∑ i, ∑ j, ∑ k, tri A i j k := by
  let f := fun (p : Gens m) x => Real.exp (gen (d:=d) p x)
  let g := fun (i : Fin (m+1)) (j k : Fin m) x =>
    f (.inl (i,j)) x * f (.inr (.inl (j,k))) x * f (.inr (.inr (i,k))) x
  have hf (p) : On U (f p) := on_exp (gen_on p)
  have hg (i j k) : On U (g i j k) := ((hf _).mul (hf _)).mul (hf _)
  have ht (i j) : On U (fun x => ∑ k, g i j k x) :=
    fun x hx => Finset.analyticAt_fun_sum Finset.univ fun k _ => hg i j k x hx
  have h (i) : On U (fun x => ∑ j, ∑ k, g i j k x) :=
    fun x hx => Finset.analyticAt_fun_sum Finset.univ fun j _ => ht i j x hx
  change A.val (fun x => ∑ i, ∑ j, ∑ k, g i j k x) = _
  rw [A.total h]
  apply Finset.sum_congr rfl
  intro i _
  rw [A.total (ht i)]
  apply Finset.sum_congr rfl
  intro j _
  rw [A.total (hg i j)]
  apply Finset.sum_congr rfl
  intro k _
  unfold g
  rw [A.mul ((hf _).mul (hf _)) (hf _),A.mul (hf _) (hf _)]
  rfl

end MatrixComplexity.TensorAttention
