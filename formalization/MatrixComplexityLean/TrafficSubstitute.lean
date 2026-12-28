import MatrixComplexityLean.TrafficBlocks

/-! # A complete block substitution compiler on division-free circuits -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {q : Task X O} {A : Set (Scalar X)}
abbrev Seed (X I : Type) (h : ℕ) := Data X → I → Cell h → ℝ

def rowJet (L R : Seed X I h) (P : Program I n) (i : Fin n) : Packet X h :=
  fun x => P.evalJet 0 (L x) (R x) i

theorem fixed_row (L R : Seed X I h) (P : Program I n) (i : Fin n) :
    FixedValue (rowJet L R P i) := ⟨P.eval 0 i, fun _ => Program.evalJet_value_eq_eval _ _ _ _ _⟩

def Feeds (A : Set (Scalar X)) (L : Seed X I h) :=
  ∀ i k, Available A (fun x => L x i k)

theorem Ready.use {S : State X O} {f : Scalar X} (h : Ready S A)
    (hf : Available A f) : Available S.slow f := hf.elim (h _) Or.inr

theorem jet_job (hm : blockMemory h ≤ q.mem) {L R : Seed X I h} (hl : Feeds A L)
    (hr : Feeds A R) (P : Program I n) (hp : P.DivisionFree) :
    Job q A (⋃ i, block (rowJet L R P i)) (P.arithmeticCount * blockTransfers h) := by
  induction P with
  | empty =>
    rw [Program.arithmeticCount,zero_mul]
    apply Job.unit
    intro f hf
    obtain ⟨i,_⟩ := mem_iUnion.mp hf
    exact Fin.elim0 i
  | @push n P ins ih =>
    let B := ⋃ i, block (rowJet L R P i)
    have hs (i j : Fin n) : block (rowJet L R P i) ∪ block (rowJet L R P j) ⊆ A ∪ B :=
      union_subset ((subset_iUnion (fun i => block (rowJet L R P i)) i).trans subset_union_right)
        ((subset_iUnion (fun i => block (rowJet L R P i)) j).trans subset_union_right)
    rw [Program.arithmeticCount,Nat.add_mul]
    refine Job.push (V:=fun i => block (rowJet L R (P.push ins) i))
      (W:=fun i => block (rowJet L R P i)) (ih hp.1) ?_ (fun _ => rfl)
    cases ins with
    | constant c =>
      rw [Gate.arithmeticCost,zero_mul]
      apply Job.free
      rintro S _ _ ⟨(i|i|i),rfl⟩
      all_goals exact Or.inr ⟨0,by funext x; simp [lane,leftLane,rightLane,mixedLane,rowJet,Program.evalJet,Program.runWith,Gate.runWith,
        Jet.constant]⟩
    | input i =>
      rw [Gate.arithmeticCost,zero_mul]
      apply Job.free
      rintro S hS _ ⟨(k|k|k),rfl⟩
      · exact hS.use (available_mono (hl i k) subset_union_left)
      · exact hS.use (available_mono (hr i k) subset_union_left)
      · exact Or.inr ⟨0,by funext x;simp [lane,mixedLane,rowJet,Program.evalJet,Program.runWith,Gate.runWith,Jet.input]⟩
    | add i j =>
      exact (add_job (rowJet L R P i) (rowJet L R P j) hm).relax (hs i j) Subset.rfl
        (by simp [Gate.arithmeticCost])
    | sub i j =>
      exact (sub_job (rowJet L R P i) (rowJet L R P j) hm).relax (hs i j) Subset.rfl
        (by simp [Gate.arithmeticCost])
    | unary => exact False.elim hp.2
    | binary op i j =>
      have ho : op = Binary.mul := hp.2
      subst op
      exact (mul_job (fixed_row L R P i) (fixed_row L R P j) hm).relax (hs i j)
        Subset.rfl (by simp [Gate.arithmeticCost])

theorem mixed_identity {F : ℝ → ℝ → ℝ} {a b c d v : ℝ}
    (h : SliceJet F a b c d) (he : ∀ s t, F s t = s * t * v) : d = v := by
  have hh : leftSlope F = fun t => t*v := by
    funext t
    unfold leftSlope
    rw [show (fun s => F s t) = fun s => s*t*v from funext fun s => he s t]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const t).mul_const v).deriv
  have h' := h.mixed
  rw [hh] at h'
  simpa using h'.unique ((hasDerivAt_id' (0:ℝ)).mul_const v)

end MatrixComplexity.Communication
