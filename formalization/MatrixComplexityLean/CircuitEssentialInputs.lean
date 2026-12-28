import MatrixComplexityLean.ClippingInputDependence
import MatrixComplexityLean.LocalPolynomialSimulation

/-!
# Essential coordinates for locally correct programs

For a target analytic along every complete affine line, a restriction
to a small open domain cannot turn a genuine dependence into independence
or turn a non-projection into a projection.
-/

noncomputable section

namespace MatrixComplexity.CircuitWork

open PerExampleGradientClipping AnalyticTaylor ExactPolynomialAttention.JetCircuit Filter Set
open scoped Topology

variable {I J : Type*} {s D : ℕ} {U : Set (Data I)} {f : Data I → ℝ} {F : Data I → Data J}

def LineAnalytic (f : Data I → ℝ) : Prop :=
  ∀ b x, AnalyticOnNhd ℝ (fun t => f (line b x t)) univ

theorem LineDegree.analytic (hf : LineDegree f D) : LineAnalytic f := by
  intro b x
  obtain ⟨p, _, hp⟩ := hf b x
  rw [funext hp]
  exact fun y _ => analytic_polynomial p y

theorem line_mem {b : Data I} (hu : U ∈ 𝓝 b) (x : Data I) :
    ∀ᶠ t in 𝓝 (0 : ℝ), line b x t ∈ U := by
  have h : Tendsto (line b x) (𝓝 0) (𝓝 b) := by
    simpa using (line_continuous b x).continuousAt (x := 0) |>.tendsto
  exact h hu

theorem LineAnalytic.agree {g : Data I → ℝ} (hf : LineAnalytic f) (hg : LineAnalytic g)
    {b : Data I} (hu : U ∈ 𝓝 b) (agr : ∀ x ∈ U, f x = g x) (x : Data I) :
    f x = g x := by
  let dx := fun i => x i - b i
  have he := (hf b dx).eq_of_eventuallyEq (hg b dx)
    ((line_mem hu dx).mono (fun t ht => agr _ ht))
  simpa only [dx, line_translate_one] using congrFun he 1

theorem fanin_bound [Fintype I] {b : Data I} (hu : U ∈ 𝓝 b) (hc : EAC U F s)
    (ha : ∀ j, LineAnalytic (fun z => F z j))
    (hn : ∀ j i, ∃ z, F z j ≠ z i)
    (hd : ∀ i, ∃ j x y, (∀ k, k ≠ i → x k = y k) ∧ F x j ≠ F y j) :
    Fintype.card I ≤ 2*s := by
  classical
  obtain ⟨c, hsize, _, hv⟩ := hc
  have hn' (j : J) : clippingDirectInput c.program (c.port j) = none := by
    cases he : clippingDirectInput c.program (c.port j) with
    | none => rfl
    | some i =>
      exfalso
      obtain ⟨z, hz⟩ := hn j i
      apply hz
      apply (ha j).agree (LineDegree.coord i).analytic hu
      intro x hx
      exact (congrFun (hv x hx).2 j).symm.trans (eval_of_clippingDirectInput _ _ he x)
  have hsub : Finset.univ ⊆ clippingConsumedInputs c.program := by
    intro i _
    by_contra hmiss
    obtain ⟨j,x,y,hxy,hne⟩ := hd i
    let dx := fun k => x k - b k
    let dy := fun k => y k - b k
    have he : (fun t => F (line b dx t) j) =ᶠ[𝓝 (0 : ℝ)] fun t => F (line b dy t) j := by
      filter_upwards [line_mem hu dx, line_mem hu dy] with t hx hy
      rw [← (hv _ hx).2, ← (hv _ hy).2]
      apply eval_eq_of_agree_clippingInputDependencies
      intro k hk
      simp only [clippingInputDependencies, hn', Option.toFinset_none, Finset.union_empty] at hk
      have hki : k ≠ i := by rintro rfl; exact hmiss hk
      simp [line, dx, dy, hxy k hki]
    have he' := (ha j b dx).eq_of_eventuallyEq (ha j b dy) he
    apply hne
    simpa only [dx,dy,line_translate_one] using congrFun he' 1
  have hbound := (Finset.card_le_card hsub).trans (clippingConsumedInputs_card_le c.program)
  rw [Finset.card_univ, clippingProgramCost_eq_arithmeticCount] at hbound
  exact hbound.trans (Nat.mul_le_mul_left _ hsize)

end MatrixComplexity.CircuitWork
