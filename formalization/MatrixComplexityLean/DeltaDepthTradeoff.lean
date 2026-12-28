import MatrixComplexityLean.DeltaAsymptoticProviders
import MatrixComplexityLean.DeltaUniformUpperExponent

/-!
# A single work-optimal depth bound and restriction of value channels

The depth coefficient is chosen before the work tolerance. Minimization
at that fixed depth gives one family with vanishing work slack. Wider
circuits can be evaluated on zero-padded value columns without changing
their work or depth.
-/

noncomputable section
namespace MatrixComplexity.DeltaRule
open Filter AsymptoticCosts MatrixProductVerification.AnalyticRank
open scoped Topology

def deltaExponent (b : ℝ) := 1 - b + sInf {τ | LongFirstRankBigO b τ}

/-- Theorem 3.1(i), with one common depth constant. -/
theorem divisionFree_delta_growth (m : ℕ → ℕ) {b : ℝ}
    (hb : 0 < b) (hb₁ : b ≤ 1)
    (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hmLower : LowerBound (fun N => (m N : ℝ)) b)
    (hmUpper : Admissible (fun N => (m N : ℝ)) b) :
    ∃ D > (0 : ℝ), ∃ error : ℕ → ℝ, Tendsto error atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, ∃ C : ArithmeticDeltaCircuit N N (m N),
        C.Computes ∧ C.program.DivisionFree ∧
        (C.program.depth : ℝ) ≤ D * (Real.log (N : ℝ) ^ 2 +
          ((N : ℝ) / (m N : ℝ)) * Real.log (N : ℝ)) ∧
        (C.program.arithmeticCount : ℝ) = (N : ℝ) ^ (deltaExponent b + error N) := by
  obtain ⟨B,hB,h⟩ := uniform_deltaSubprogramBounds m hb hb₁ hbudget hmUpper
  unfold deltaExponent
  rw [← poweredOuterRankExponent_eq_longFirst hb]
  refine ⟨2*B,by positivity,?_⟩
  apply exists_compiledDelta_growth_of_uniform_depth m _ hb hbudget hmLower hmUpper
  intro ε hε
  obtain ⟨A,hA,hc⟩ := exists_compiledDelta_with_depth_constant m hb hε hbudget hmLower hB (h ε hε)
  refine ⟨A,hA,hc.mono ?_⟩
  rintro N ⟨C,hc,hf,hw,hd⟩
  exact ⟨C,hc,hf,hd,hw⟩

variable {N d m r : ℕ}

def valuePadding (N d m r : ℕ) : FinDeltaCoordinate N d r → ℝ ⊕ FinDeltaCoordinate N d m
  | .gate t => .inr (.gate t)
  | .key t i => .inr (.key t i)
  | .query t i => .inr (.query t i)
  | .value t c => if hc : c.val < m then .inr (.value t ⟨c.val,hc⟩) else .inl 0

theorem finDeltaReadoutAt_padding (h : m ≤ r) (x : FinDeltaCoordinate N d m → ℝ)
    (t : Fin N) (c : Fin m) :
    finDeltaReadoutAt (substitutedInput (valuePadding N d m r) x) t (Fin.castLE h c) =
      finDeltaReadoutAt x t c := by
  let y := substitutedInput (valuePadding N d m r) x
  have hval (i) : y (.value i (Fin.castLE h c)) = x (.value i c) := by
    simp [y,substitutedInput,valuePadding,c.isLt]
  have hfold (l : List (Fin N)) (S : FinDeltaState d r) (T : FinDeltaState d m)
      (hcol : ∀ i, S i (Fin.castLE h c) = T i c) :
      ∀ i, (l.foldl (finDeltaUpdate y) S) i (Fin.castLE h c) =
        (l.foldl (finDeltaUpdate x) T) i c := by
    induction l generalizing S T with
    | nil => exact hcol
    | cons a l ih =>
      apply ih
      intro i
      simp only [finDeltaUpdate,hcol,hval]
      rfl
  unfold finDeltaReadoutAt finDeltaStateAt
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact congrArg (fun z => x (.query t i) * z) (hfold _ 0 0 (fun _ => rfl) i)

theorem restrict_delta_channels (h : m ≤ r) (C : ArithmeticDeltaCircuit N d r)
    (hc : C.Computes) (hf : C.program.DivisionFree) :
    ∃ Q : ArithmeticDeltaCircuit N d m, Q.Computes ∧ Q.program.DivisionFree ∧
      Q.program.depth = C.program.depth ∧ Q.program.arithmeticCount = C.program.arithmeticCount := by
  let f := valuePadding N d m r
  let P := C.program.substituteInputs f
  have hfree : P.DivisionFree := (C.program.divisionFree_substituteInputs f).mpr hf
  have hallowed : P.UsesPrimitives Set.univ ∅ := by
    suffices ∀ {n : ℕ} (Q : Program (FinDeltaCoordinate N d m) n),
        Q.DivisionFree → Q.UsesPrimitives Set.univ ∅ from this P hfree
    intro n Q hQ
    induction Q with
    | empty => trivial
    | push prev g ih =>
      refine ⟨ih hQ.1,?_⟩
      cases g with
      | constant _ => exact Set.mem_univ _
      | unary _ _ => exact False.elim hQ.2
      | binary _ _ _ => exact Or.inl hQ.2
      | _ => trivial
  refine ⟨⟨C.registers,P,fun t c => C.output t (Fin.castLE h c)⟩, ⟨hallowed,?_⟩, hfree,
    C.program.depth_substituteInputs f, C.program.arithmeticCount_substituteInputs f⟩
  intro x
  refine ⟨P.standardRegularAt_of_divisionFree hfree x,fun t c => ?_⟩
  exact (C.program.eval_substituteInputs f x _).trans
    (((hc.2 (substitutedInput f x)).2 t _).trans (finDeltaReadoutAt_padding h x t c))

end MatrixComplexity.DeltaRule
