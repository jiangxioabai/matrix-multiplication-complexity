import MatrixComplexityLean.TopLocalGraph

/-! # Combining two frozen paths with signed input wires -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


open ReverseCompiler

theorem add_signed {R : Type} (d : Code X R) (w : Wire X) :
    ∃ c : Code X (Option R), c.nonlinearCount = d.nonlinearCount ∧
      ∀ x, (c.RegularAt x ↔ d.RegularAt x) ∧ c.value x none = Wire.read x w ∧
        ∀ i, c.value x (some i) = d.value x i := by
  cases w with
  | fixed a =>
    exact ⟨d.constantWire a,rfl,fun x => ⟨by simp,by simp [Wire.read],fun i => by simp⟩⟩
  | take a =>
    exact ⟨d.append (.input a),rfl,fun x => ⟨by
        change d.RegularAt x ∧ True ↔ _
        simp,by rw [Code.value_append_new]; rfl,fun i => by simp⟩⟩
  | neg a =>
    let e := d.append (.input a)
    let c := (e.constantWire 0).subWire none (some none)
    refine ⟨c.view (fun | none => none | some i => some (some (some i))),rfl,?_⟩
    intro x
    refine ⟨?_,?_,?_⟩
    · simp only [Code.regularAt_view,c,Code.regularAt_subWire,Code.regularAt_constantWire]
      change d.RegularAt x ∧ True ↔ _
      simp
    · simp [c,e,Code.value_append_new,Gate.runWith,Wire.read]
    · intro i; simp [c,e]

theorem signed_code_fin (n : ℕ) (w : Fin n → Wire X) :
    ∃ c : Code X (Fin n), c.nonlinearCount = 0 ∧ ∀ x, c.RegularAt x ∧
      ∀ i, c.value x i = Wire.read x (w i) := by
  induction n with
  | zero => exact ⟨Code.ofProgram .empty,rfl,fun _ => ⟨trivial,fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    obtain ⟨d,hd,hs⟩ := ih (w ∘ Fin.succ)
    obtain ⟨c,hc,ht⟩ := add_signed d (w 0)
    refine ⟨c.view (Fin.cases none some),hc.trans hd,fun x =>
      ⟨(ht x).1.mpr (hs x).1,?_⟩⟩
    intro i
    refine Fin.cases (ht x).2.1 (fun j => ?_) i
    simp only [Code.value_view,Fin.cases_succ]
    exact ((ht x).2.2 j).trans ((hs x).2 j)

theorem signed_code (w : A → Wire X) :
    ∃ c : Code X A, c.nonlinearCount = 0 ∧ ∀ x, c.RegularAt x ∧
      ∀ i, c.value x i = Wire.read x (w i) := by
  let e := Fintype.equivFin A
  obtain ⟨c,hc,ht⟩ := signed_code_fin _ (w ∘ e.symm)
  exact ⟨c.view e,hc,fun x => ⟨(ht x).1,fun i => by simpa using (ht x).2 (e i)⟩⟩

def moveTest {a b : ℕ} (f : Fin a → Fin b) (s : PathTest a) : PathTest b :=
  ⟨f s.left,f s.right,s.sign⟩

theorem test_map {a b : ℕ} (f : Fin a → Fin b) (s : List (PathTest a)) (x : Data (Fin b))
    (y : Data (Fin a)) (h : ∀ i, x (f i) = y i) :
    (∀ t ∈ s.map (moveTest f), t.sign.holds (t.difference x)) ↔
      ∀ t ∈ s, t.sign.holds (t.difference y) := by
  simp [moveTest,PathTest.difference,h]

theorem combined_path (P Q : ArithmeticPath X) (a b : X → Wire A) :
    ∃ R : ArithmeticPath A, nonlinear R = nonlinear P + nonlinear Q ∧
      ∀ x, R.realized x ↔
      P.realized (fun i => Wire.read x (a i)) ∧ Q.realized (fun i => Wire.read x (b i)) := by
  obtain ⟨c,hc,ht⟩ := signed_code (Sum.elim a b)
  let d := c.inlineProgram (P.program.renameInputs Sum.inl)
  let k : X → Fin P.registers ⊕ X ⊕ X := Sum.inr ∘ Sum.inr
  let e := d.inlineProgram (Q.program.renameInputs k)
  let f (i) := e.port (.inr (.inl i))
  let g (j) := e.port (.inl j)
  refine ⟨⟨_,e.program,P.tests.map (moveTest f) ++ Q.tests.map (moveTest g)⟩,?_,?_⟩
  · change e.nonlinearCount = _
    simp [e,d,Code.inlineProgram_nonlinearCount,hc,nonlinear]
  intro x
  let y := fun i => Wire.read x (a i)
  let z := fun i => Wire.read x (b i)
  have hy : c.value x ∘ Sum.inl = y := funext (fun _ => (ht x).2 _)
  have hz : d.value x ∘ k = z := by
    funext i
    simpa [d,k] using (ht x).2 (.inr i)
  have hr : e.RegularAt x ↔ P.program.StandardRegularAt y ∧ Q.program.StandardRegularAt z := by
    rw [Code.inlineProgram_regularAt,Program.regular_renameInputs,hz,
      Code.inlineProgram_regularAt,Program.regular_renameInputs,hy]
    simp only [(ht x).1,true_and]
  have hf (i) : e.program.eval x (f i) = P.program.eval y i := by
    change e.value x (.inr (.inl i)) = _
    rw [Code.inlineProgram_value_outer,Code.inlineProgram_value_register,Program.eval_renameInputs,hy]
  have hg (i) : e.program.eval x (g i) = Q.program.eval z i := by
    change e.value x (.inl i) = _
    rw [Code.inlineProgram_value_register,Program.eval_renameInputs,hz]
  simp only [ArithmeticPath.realized,List.forall_mem_append,
    test_map _ _ _ _ hf,test_map _ _ _ _ hg]
  change (e.RegularAt x ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _)
  rw [hr]
  tauto

end MatrixComplexity.BatchedTop1
