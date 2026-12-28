import MatrixComplexityLean.VerificationTameStrip
import MatrixComplexityLean.ArithmeticCircuitInlining

/-!
# The accepting-path theorem for real bilinear verification

The tree can use any fixed ordering of coordinate inputs. In particular,
the order of matrix entries need not be the order used by the minimizer
selection. The bound counts nonlinear gates of the original path.
-/

noncomputable section
namespace MatrixComplexity.MatrixProductVerification
open FirstOrder Set Filter AnalyticRank BilinearAlgorithms ArithmeticPath
open scoped Topology

variable {X Y I J E : Type}

@[simp] theorem AnalyticRank.Program.nonlinearCount_renameInputs {n : ℕ} (P : Program X n)
    (f : X → Y) : (P.renameInputs f).nonlinearCount = P.nonlinearCount := by
  induction P with
  | empty => rfl
  | push prev g ih =>
    cases g <;> simp [Program.renameInputs, Gate.renameInputs,
      Program.nonlinearCount, Gate.nonlinearCost, ih]

@[simp] theorem AnalyticRank.Program.regular_renameInputs {n : ℕ} (P : Program X n)
    (f : X → Y) (q : Y → ℝ) :
    (P.renameInputs f).StandardRegularAt q ↔ P.StandardRegularAt (q ∘ f) := by
  induction P with
  | empty => rfl
  | push prev g ih =>
    cases g <;> simp [Program.renameInputs, Gate.renameInputs,Program.StandardRegularAt,ih]

def ArithmeticPath.renameInputs (P : ArithmeticPath X) (f : X → Y) : ArithmeticPath Y :=
  ⟨P.registers,P.program.renameInputs f,P.tests⟩

theorem ArithmeticPath.rename_region (P : ArithmeticPath X) (f : X → Y)
    {B Z : Type} (read : B × Z → Y → ℝ) :
    (P.renameInputs f).region read = P.region (fun q => read q ∘ f) := by
  simp [ArithmeticPath.renameInputs,ArithmeticPath.region]
  rfl

theorem ArithmeticPath.rename_potential (P : ArithmeticPath X) (f : X → Y) (q : Y → ℝ) :
    (P.renameInputs f).program.equalityPotential (P.renameInputs f).equalities q =
      P.program.equalityPotential P.equalities (q ∘ f) := by
  simp [ArithmeticPath.renameInputs,ArithmeticPath.equalities,Program.equalityPotential]

/-- Pull back a real border decomposition along a coordinate map in
the third factor. This also works for empty coordinate blocks. -/
theorem border_pull_output {T : I × (J × E) → ℝ} {r : ℕ}
    (h : T ∈ closure {M | CoefficientRankAtMost M r}) (f : Y → E) :
    (fun e : I × (J × Y) => T (e.1,e.2.1,f e.2.2)) ∈
      closure {M | CoefficientRankAtMost M r} := by
  let pull (M : I × (J × E) → ℝ) (e : I × (J × Y)) := M (e.1,e.2.1,f e.2.2)
  have hc : Continuous pull := continuous_pi (fun _ => continuous_apply _)
  apply (closure_minimal (s := {M | CoefficientRankAtMost M r})
      (t := pull ⁻¹' closure {M | CoefficientRankAtMost M r}) ?_
      (isClosed_closure.preimage hc)) h
  rintro M ⟨ι,S,a,b,c,hc',he⟩
  exact subset_closure (show CoefficientRankAtMost (pull M) r from
    ⟨ι,S,a,b,fun i k => c i (f k),hc',fun e => he (e.1,e.2.1,f e.2.2)⟩)

variable [Fintype X] [Fintype I] [Fintype J] [Fintype E]

theorem inputWithClaim_elim {A : Type} [Fintype A] (u : A → ℝ) (z : E → ℝ) :
    inputWithClaim (u,z) = Sum.elim u z := by
  funext a
  cases a <;> simp [inputWithClaim]

/-- Exact verification in coordinates. There is no promise on the
claimed value and no uniformity assumption across input sizes. -/
def VerifiesBilinear (tree : ArithmeticDecisionTree X 0) (wire : X → ((I ⊕ J) ⊕ E))
    (T : I × (J × E) → ℝ) : Prop :=
  ∀ u z, tree.accepts .empty (Sum.elim u z ∘ wire) ↔ z = joinedValue T u

/-- The stronger open-set form of Theorem 3.1. -/
theorem accepting_path_border_bound (wilkie : Wilkie) (smooth : SmoothCellDecomposition)
    (tree : ArithmeticDecisionTree X 0) (wire : X → ((I ⊕ J) ⊕ E))
    (T : I × (J × E) → ℝ) (hver : VerifiesBilinear tree wire T) :
    ∃ (P : ArithmeticPath X) (U : Set ((I ⊕ J) → ℝ)),
      P ∈ tree.paths .empty [] ∧ IsOpen U ∧ U.Nonempty ∧
      (∀ u ∈ U, P.realized (Sum.elim u (joinedValue T u) ∘ wire)) ∧
      P.program.nonlinearCount ≤ tree.nonlinearBound ∧
      T ∈ closure {M | CoefficientRankAtMost M (6 * P.program.nonlinearCount)} := by
  classical
  obtain ⟨L,inst,F,o⟩ := wilkie
  let l := Fintype.card E
  let e : E ≃ Fin l := Fintype.equivFin E
  let S (t : I × (J × Fin l)) := T (t.1,t.2.1,e.symm t.2.2)
  let f : X → (I ⊕ J) ⊕ Fin l := Sum.map id e ∘ wire
  let read := fun q : ((I ⊕ J) → ℝ) × (Fin l → ℝ) => inputWithClaim q ∘ f
  have heq (u z) : read (u,z) = Sum.elim u (z ∘ e) ∘ wire := by
    funext a
    simp only [read,inputWithClaim_elim,Function.comp_apply,f]
    cases wire a <;> rfl
  have ht (u) : joinedValue S u ∘ e = joinedValue T u := by
    funext a
    simp [joinedValue,bilinearValue,S]
  have hver' (u z) : tree.accepts .empty (read (u,z)) ↔ z = joinedValue S u := by
    rw [heq,hver u,← ht]
    exact ⟨fun h => funext fun k => by simpa using congrFun h (e.symm k),
      fun h => by rw [h]⟩
  have hcont : Continuous read :=
    continuous_pi fun i => (continuous_apply (f i)).comp continuous_inputWithClaim
  obtain ⟨P,U,K,hP,hcount,_,ho,hn,_,hr,hi,ha,hz⟩ :=
    tree.exists_frozen_arithmetic_path read hcont _ (joinedValue_continuous S) hver'
  refine ⟨P,U,hP,ho,hn,?_,hcount,?_⟩
  · intro u hu
    simpa only [heq,ht] using ha u hu
  · have h := (P.renameInputs f).border_of_frozen F o (smooth L F o) S ho hn
      (K := K) (by rw [rename_region]; exact hr) hi (by
        intro u hu z hzk
        rw [rename_potential]
        exact hz _ hu _ hzk)
    have hb := border_pull_output h e
    simpa only [S,Equiv.symm_apply_apply,ArithmeticPath.renameInputs,
      Program.nonlinearCount_renameInputs] using hb

end MatrixComplexity.MatrixProductVerification
