import MatrixComplexityLean.PrecisionSlots

/-! # The same matrix polynomial at every base point -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}

open RidgePrediction
namespace Hessian

def start (I J : Type) : Graph I J 0 := ⟨Fin.elim0,Fin.elim0,fun _ => .zero⟩

inductive Legal : ∀ {n : ℕ}, Graph I J n → ℕ → Prop where
  | nil : Legal (start I J) 0
  | load {n s : ℕ} {G : Graph I J n} : Legal G s → ∀ l r, Legal (G.load l r) s
  | step {n s : ℕ} {G : Graph I J n} : Legal G s → ∀ a b, Legal (G.step s a b) (s+1)

theorem Legal.small {G : Graph I J n} (h : Legal G s) : Small G s := by
  induction h with
  | nil => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ => ⟨le_rfl,le_rfl⟩⟩
  | load _ _ _ ih => exact ih.load _ _
  | step _ _ _ ih => exact ih.step _ _

theorem construct (P : Program X n) (u : Leaf X I) (v : Leaf X J) :
    ∃ G : Graph I J n, Legal G P.arithmeticCount ∧ Fits G P u v := by
  induction P with
  | empty =>
    refine ⟨start I J,.nil,fun x w => ⟨0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩⟩
    intro i j
    simp [start,Formula.ev]
  | @push n P g ih =>
    obtain ⟨G,hg,hf⟩ := ih
    cases g with
    | constant c =>
      exact ⟨_,hg.load (fun _ => false) (fun _ => false),hf.load
        (by exact fun _ => ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩)⟩
    | input x =>
      exact ⟨_,hg.load (u x) (v x),hf.load
        (by exact fun _ => ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩)⟩
    | add a b =>
      refine ⟨_,hg.step a b,hf.step hg.small ?_⟩
      intro x
      refine ⟨1,1,0,0,0,0,?_,?_,?_⟩
      all_goals
        intros
        simp only [jets,Program.evalJet,Program.runWith,Gate.runWith,
          Fin.cons_zero,Jet.add,Jet.binaryRowLeft,Jet.binaryRowRight,
          AnalyticRank.product,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        <;> ring
    | sub a b =>
      refine ⟨_,hg.step a b,hf.step hg.small ?_⟩
      intro x
      refine ⟨1,-1,0,0,0,0,?_,?_,?_⟩
      all_goals
        intros
        simp only [jets,Program.evalJet,Program.runWith,Gate.runWith,
          Fin.cons_zero,Jet.sub,Jet.binaryRowLeft,Jet.binaryRowRight,
          AnalyticRank.product,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        <;> ring
    | unary op a =>
      refine ⟨_,hg.step a a,hf.step hg.small ?_⟩
      intro x
      let A := (jets P u v x a).value
      refine ⟨op.first A,0,op.second A,0,0,0,?_,?_,?_⟩
      all_goals
        intros
        simp only [A,jets,Program.evalJet,Program.runWith,Gate.runWith,
          Fin.cons_zero,Jet.unary,Jet.binaryRowLeft,Jet.binaryRowRight,
          AnalyticRank.product,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        <;> ring
    | binary op a b =>
      refine ⟨_,hg.step a b,hf.step hg.small ?_⟩
      intro x
      let A := (jets P u v x a).value
      let B := (jets P u v x b).value
      refine ⟨op.dx A B,op.dy A B,op.dxx A B,op.dxy A B,op.dyx A B,op.dyy A B,?_,?_,?_⟩
      all_goals
        intros
        simp only [A,B,jets,Program.evalJet,Program.runWith,Gate.runWith,
          Fin.cons_zero,Jet.binary,Jet.binaryRowLeft,Jet.binaryRowRight,
          AnalyticRank.product,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        <;> ring

end Hessian

end MatrixComplexity.AttentionPrecision
