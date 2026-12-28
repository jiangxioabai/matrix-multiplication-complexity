import MatrixComplexityLean.LogFormsReal
import MatrixComplexityLean.MemoryResponses
import MatrixComplexityLean.MemoryVariations

/-! # Recovery from slot perturbations on the graph of the forward pass -/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention

open CircuitWork ArithmeticInputCode MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler
open Set

variable {n d q : ℕ}

open Functional

variable {H : Type} (P : Protocol n d q)

abbrev scoresTest (n d : ℕ) := observe (diffs (n := n) (d := d))
abbrev traceTest (u : H → Fin P.load.length) :=
  observe (readPorts P.load.program P.graph u)
abbrev traceSlope (u : H → Fin P.load.length) :=
  LinearMap.pi (fun i => response P 0 (u i))

/-- A test that vanishes on the backward trace is recovered from changes
of the saved values at zero. A second test, evaluation of the variation
itself, annihilates all polynomial scores and measures the slot response. -/
theorem recover_trace :
    ∃ u : Fin P.trans → Fin P.load.length, ∀ θ, traceTest P u θ = 0 →
      ∃ z, recover P z = scoresTest n d θ ∧
        ∃ φ, scoresTest n d φ = 0 ∧ traceTest P u φ = traceSlope P u z := by
  obtain ⟨u,hu⟩ := trace_ports P.load.program P.graph P.regular
  refine ⟨u,?_⟩
  intro θ ht
  obtain ⟨K,inst,alg,A,hA⟩ := MatrixComplexity.Functional.LogForms.real_prescribe (X := Arg n d) isOpen_univ
    (convex_univ (𝕜 := ℝ) (E := Data (Arg n d))).isPreconnected (mem_univ 0)
  obtain ⟨D,hd,he⟩ := hA θ
  have h : Variation A 0 θ D := ⟨isOpen_univ,mem_univ _,hd,he⟩
  obtain ⟨y,hy,hi⟩ := saved_variation P h
  have hp (v : Fin P.load.length) :
      Moves A D (fun x => P.load.program.eval (P.graph x) v)
        (fun x => response P x v (y x)) := by
    simp only [response_tangent]
    exact hu K A D θ h ht (fun x => Sum.elim 0 (y x)) hi v
  obtain ⟨φ,hφ⟩ := moves_observation A D 0
  refine ⟨y 0,?_,φ,?_,?_⟩
  · have ht' (i j : Row n) :
        response P (test d i) (P.load.port j) (y 0) = changeBack θ j (test d i) := by
      rw [← hy (test d i) 0 rfl]
      exact (hp (P.load.port j)).same (back_moves h j) (fun x _ => congrFun (P.correct x) j)
        (mem_univ _)
    funext o
    change (↑(n+1) : ℝ) * (response P (test d o.1) (P.load.port o.2.succ) (y 0) -
      response P (test d o.1) (P.load.port 0) (y 0)) = _
    rw [ht',ht']
    exact recover_change θ o
  · funext o
    exact hφ _ _ (diff_fixed h o.1 o.2.succ).move
  · funext i
    exact hφ _ _ (hp (u i))

end MatrixComplexity.MemoryRecomputationAttention
