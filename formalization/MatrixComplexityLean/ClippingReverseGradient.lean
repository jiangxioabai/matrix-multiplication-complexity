import MatrixComplexityLean.ClippingProgramTranslation
import MatrixComplexityLean.ClippingTreePaths
import MatrixComplexityLean.VerificationInputNormalization
import MatrixComplexityLean.VerificationReverseGradient

/-!
# One reverse computation for every marked batch partial derivative

The marked batch entry is positive, so taking the gradient of half its
square preserves all derivative ratios. This lets one use the existing
equality-potential reverse compiler with a single residual.
-/

namespace MatrixComplexity.PerExampleGradientClipping

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler
open MatrixProductVerification.ReverseChain Filter Set
open scoped Topology

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem source_toTape_eq {n : ℕ} (P : Source X n) (input : X → ℝ) :
    P.toTape input = P.toProgram.differentialTape input := by
  induction P with
  | empty => rfl
  | push prev gate ih =>
    simp only [Source.toTape, Source.toProgram, Program.differentialTape]
    rw [ih]
    cases gate <;> rfl

private theorem dot_coordinate (v : X → ℝ) (x : X) :
    dot v (fun y => if y = x then 1 else 0) = v x := by
  unfold dot
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

/-- A regular frozen path computing a scalar on an open set gives one
regular extended-arithmetic program for all partials of half its square. -/
theorem exists_squareGradient_program {n : ℕ} (P : Program X n) (out : Fin n)
    {U : Set (X → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) (f : (X → ℝ) → ℝ)
    (hP : ∀ z ∈ U, clipRegularAt z P ∧ P.eval z out = f z) :
    ∃ C : Code X X, C.arithmeticCount ≤ 15 * P.arithmeticCount + 3 ∧
      ∀ z ∈ U, C.RegularAt z ∧ ∀ x, C.value z x =
        deriv (fun t : ℝ => (f (fun y => z y + t * (if y = x then 1 else 0))) ^ 2 / 2) 0 := by
  let translated := translateSquareRoots P
  let padded := translated.constantWire 0
  let tests : List (Fin padded.length × Fin padded.length) := [(padded.port (some out), padded.port none)]
  have hforward (z : X → ℝ) (hz : z ∈ U) : padded.RegularAt z :=
    (Code.regularAt_constantWire translated 0 z).mpr (translateSquareRoots_spec P z (hP z hz).1).1
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨Q, hQ⟩ := exists_source_of_standardRegularAt padded.program z₀ (hforward z₀ hz₀)
  obtain ⟨C, hcost, _, hval, hreg⟩ := Q.exists_exactReverse tests
  refine ⟨C, ?_, ?_⟩
  · have hcount : Q.toProgram.arithmeticCount = translated.arithmeticCount := by
      rw [hQ]
      change padded.arithmeticCount = _
      simp [padded, Code.constantWire, Gate.arithmeticCost]
    rw [hcount] at hcost
    have ht := translateSquareRoots_cost P
    have htests : tests.length = 1 := rfl
    refine hcost.trans ?_
    unfold translated
    rw [htests]
    omega
  · intro z hz
    have hQr : Q.toProgram.StandardRegularAt z := hQ.symm ▸ hforward z hz
    refine ⟨hreg z hQr, ?_⟩
    intro x
    let direction : X → ℝ := fun y => if y = x then 1 else 0
    let line (t : ℝ) : X → ℝ := fun y => z y + t * direction y
    have hDeriv := Q.toProgram.hasDerivAt_equalityPotential tests z direction hQr
    have hcoord : C.value z x = Q.toProgram.equalityGradient tests z x := by
      have heq := congrFun (hval z) x
      rw [heq]
      simpa only [Program.equalityGradient, source_toTape_eq] using Q.compileReverse_values tests z x
    have hline : Continuous line := continuous_pi fun y =>
      continuous_const.add (continuous_id.mul continuous_const)
    have hzero : line 0 = z := by ext y; simp [line]
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, line t ∈ U :=
      hline.continuousAt.eventually (hU.mem_nhds (hzero.symm ▸ hz))
    have hlocal : (fun t => Q.toProgram.equalityPotential tests (line t)) =ᶠ[𝓝 0]
        (fun t => f (line t) ^ 2 / 2) := by
      filter_upwards [hnear] with t ht
      have hactual := (translateSquareRoots_spec P (line t) (hP _ ht).1).2 out
      rw [hQ]
      simp only [Program.equalityPotential, tests, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      change ((padded.value (line t) (some out) - padded.value (line t) none) ^ 2) / 2 = _
      simp only [padded, Code.value_constantWire_old, Code.value_constantWire_new,
        translated, hactual, (hP _ ht).2, sub_zero]
    rw [hcoord, ← hlocal.deriv_eq]
    simpa only [line, direction, dot_coordinate] using hDeriv.deriv.symm

/-- A legal computation tree yields a single compiled reverse arithmetic
program on a nonempty ball, with a cost controlled by the original tree. -/
theorem ClippingDecisionTree.exists_compiled_squareGradient {Y : Type*}
    (tree : ClippingDecisionTree X Y 0) (target : (X → ℝ) → Y → ℝ) (out : Y)
    {U : Set (X → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hcorrect : ∀ x ∈ U, tree.eval x Fin.elim0 = some (target x)) :
    ∃ (V : Set (X → ℝ)) (C : Code X X), V ⊆ U ∧ IsOpen V ∧ V.Nonempty ∧
      C.arithmeticCount ≤ 15 * tree.maximumCost + 3 ∧
      ∀ z ∈ V, C.RegularAt z ∧ ∀ x, C.value z x =
        deriv (fun t : ℝ => (target (fun y => z y + t * (if y = x then 1 else 0)) out) ^ 2 / 2) 0 := by
  obtain ⟨center, radius, m, P, output, _, hr, hsub, hreg, _, hval, _, hcost⟩ :=
    tree.exists_frozen target hU hne hcorrect
  let V := Metric.ball center radius
  have hP (z : X → ℝ) (hz : z ∈ V) : clipRegularAt z P ∧ P.eval z (output out) = target z out :=
    ⟨hreg z hz, congrFun (hval z hz) out⟩
  have hneV : V.Nonempty := ⟨center, Metric.mem_ball_self hr⟩
  obtain ⟨C, hC, hCspec⟩ := exists_squareGradient_program P (output out) Metric.isOpen_ball hneV
    (fun z => target z out) hP
  rw [clippingProgramCost_eq_arithmeticCount] at hcost
  exact ⟨V, C, hsub, Metric.isOpen_ball, hneV, hC.trans (by omega), hCspec⟩

end MatrixComplexity.PerExampleGradientClipping
