import MatrixComplexityLean.HigherInputs
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Every score difference is visible in the original transcendental trace -/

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

variable [NeZero n]

def probe (d : ℕ) (p : Pair n) : Data (Input n d) :=
  assign 0 0 0 (Pi.single p.1 1) (Pi.single p.2 1)

theorem probe_zero (mode : Kind) (i : Fin n) (p q : Pair n) :
    scoreAt mode i q (probe d p) = 0 := by
  cases mode <;> simp [scoreAt,scores,probe,assign,Q,K₁,K₂,strassenScore,tensorScore,dotProduct]

theorem probe_sum (p : Pair n) (f : Pair n → ℝ) :
    (∑ q : Pair n, f q * vw q (probe d p)) = f p := by
  rw [Finset.sum_eq_single p]
  · simp [probe,vw,values,weights,assign]
  · intro q _ hn
    simp [probe,vw,values,weights,assign,Pi.single_apply]
    by_cases h : q.1 = p.1
    · simp [show q.2 ≠ p.2 from fun h' => hn (Prod.ext h h')]
    · simp [h]
  · simp

theorem probe_read (mode : Kind) (i : Fin n) (p : Pair n) :
    attention mode (probe d p) i = 1 / (Fintype.card (Pair n) : ℝ) := by
  rw [ratio,num,den]
  simp only [probe_zero, Real.exp_zero,mul_one]
  have he := probe_sum (d:=d) p (fun _ => 1)
  simp only [one_mul] at he
  simp [he]

theorem score_same (i : Fin n) (h : Variation A x₀ θ D)
    (hf : Fixed A D (fun x => attention mode x i)) (p q : Pair n) :
    θ (shift U x₀ (scoreAt mode i p)) = θ (shift U x₀ (scoreAt mode i q)) := by
  let t := fun j => θ (shift U x₀ (scoreAt mode i j))
  let f := fun x : Data (Input n d) => ∑ j, t j * ((vw j x - attention mode x i) * Real.exp (scoreAt mode i j x))
  have hf' : On univ f := fun x hx =>
    Finset.analyticAt_fun_sum Finset.univ fun j _ =>
      analyticAt_const.fun_mul (((val_on j x hx).fun_sub (attention_on mode i x hx)).fun_mul
        (on_exp (score_on mode i j) x hx))
  have he : f =ᶠ[𝓝 x₀] fun _ => 0 := by
    filter_upwards [h.isOpen.mem_nhds h.mem] with x hx
    exact h.normalized_relation hf vw (scoreAt mode i)
      (fun j => (h.coord (.inr (.inl j.1))).mul (h.coord (.inr (.inr j.2))))
      (fun j => stationary_score mode i j h.coord) (fun y _ => ratio mode y i) x hx
  have hg (p : Pair n) : t p = ∑ j, t j * (1 / (Fintype.card (Pair n) : ℝ)) := by
    have hz := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hf' (on_const 0)
      isPreconnected_univ (mem_univ x₀) he (mem_univ (probe d p))
    dsimp only [f] at hz
    simp only [probe_read,probe_zero,Real.exp_zero,mul_one,mul_sub,Finset.sum_sub_distrib] at hz
    rw [probe_sum] at hz
    exact sub_eq_zero.mp hz
  exact (hg p).trans (hg q).symm

open PreprocessedAttention

def traceSpace (U : Set (Data X)) (x₀ : Data X) (P : Source X s) :=
  Submodule.span ℚ (range (fun i => shift U x₀ (sourceTrace P id i)))

theorem difference_mem (ho : IsOpen U) (hc : IsPreconnected U)
    (hx : x₀ ∈ U) (P : Source (Input n d) s)
    (hr : ∀ x ∈ U, P.toProgram.StandardRegularAt x)
    (out : Fin n → Fin s) (he : ∀ x ∈ U, ∀ i, P.toProgram.eval x (out i) = attention mode x i)
    (i : Fin n) (p q : Pair n) :
    shift U x₀ (fun x => scoreAt mode i p x - scoreAt mode i q x) ∈ traceSpace U x₀ P := by
  apply project_of_stationary ho hc hx P hr (out i)
  intro K _ _ A D θ h hs
  rw [shift_sub,map_sub,sub_eq_zero]
  exact score_same i h (hs.congr ho (fun x hx => he x hx i)) p q

theorem subdomain {X : Type} [Fintype X] {U : Set (Data X)} (ho : IsOpen U) (hx : U.Nonempty) :
    ∃ V ⊆ U, IsOpen V ∧ IsPreconnected V ∧ V.Nonempty := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  exact ⟨_,h,Metric.isOpen_ball,(convex_ball x r).isPreconnected,x,Metric.mem_ball_self hr⟩

theorem trace_card {X : Type} [Fintype X] {U : Set (Data X)} {x₀ : Data X}
    (P : Source X s) [Fintype I] (p : I → Scalar X)
    (hli : LinearIndependent ℚ (fun i => shift U x₀ (p i)))
    (h : ∀ i, shift U x₀ (p i) ∈ traceSpace U x₀ P) :
    Fintype.card I ≤ (expLogTracePorts P).length := by
  let g := fun i => shift U x₀ (sourceTrace P id i)
  have hsub : Submodule.span ℚ (range (fun i => shift U x₀ (p i))) ≤
      Submodule.span ℚ (range g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩; exact h i
  letI : Module.Finite ℚ (Submodule.span ℚ (range g)) :=
    Module.Finite.span_of_finite ℚ (finite_range _)
  rw [← finrank_span_eq_card hli]
  exact (Submodule.finrank_mono hsub).trans (by simpa using! (finrank_range_le_card (R:=ℚ) g))

end MatrixComplexity.TensorAttention
