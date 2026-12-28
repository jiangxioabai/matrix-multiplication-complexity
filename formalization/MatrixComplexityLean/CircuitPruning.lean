import MatrixComplexityLean.VerificationReverseCompiler
import Mathlib.Data.Finset.Card

/-!
# Pruning circuits with free input and constant leaves

Even a program containing arbitrarily many redundant leaves has a
representative with at most twice its operation count plus the number
of requested outputs in total registers. The proof traverses the program
backwards, requesting at most two predecessors for a live operation.
-/

noncomputable section

namespace MatrixComplexity.CircuitTopology

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler

variable {X O : Type} {n m : ℕ}

def args : Instruction X n → Finset (Fin n)
  | .constant _ | .input _ => ∅
  | .add a b | .sub a b | .mul a b | .div a b => {a,b}
  | .exp a | .log a => {a}

theorem args_card (g : Instruction X n) : (args g).card ≤ 2 * g.toGate.arithmeticCost := by
  cases g <;> simp only [args,Instruction.toGate,Gate.arithmeticCost,Finset.card_empty,
    Finset.card_singleton,mul_one,mul_zero] <;> try decide
  all_goals exact (Finset.card_insert_le ..).trans (by simp)

def Keeps (P : Source X n) (Q : Source X m) (S : Finset (Fin n)) :=
  ∀ i ∈ S, ∃ j : Fin m, ∀ x, Q.toProgram.eval x j = P.toProgram.eval x i

theorem reroute {P : Source X n} {Q : Source X m} (g : Instruction X n)
    (keep : Keeps P Q (args g)) :
    ∃ t : Instruction X m, t.toGate.arithmeticCost = g.toGate.arithmeticCost ∧
      (∀ x, (P.push g).toProgram.StandardRegularAt x → Q.toProgram.StandardRegularAt x →
        (Q.push t).toProgram.StandardRegularAt x) ∧
      ∀ x, (Q.push t).toProgram.eval x 0 = (P.push g).toProgram.eval x 0 := by
  cases g with
  | constant c => exact ⟨.constant c,rfl,fun _ _ h => ⟨h,trivial⟩,fun _ => rfl⟩
  | input i => exact ⟨.input i,rfl,fun _ _ h => ⟨h,trivial⟩,fun _ => rfl⟩
  | add a b =>
    obtain ⟨a',ha⟩ := keep a (by simp [args])
    obtain ⟨b',hb⟩ := keep b (by simp [args])
    refine ⟨.add a' b',rfl,?_,?_⟩
    · intro x h h'
      refine ⟨h',?_⟩
      exact h.2
    · intro x
      exact congrArg₂ (· + ·) (ha x) (hb x)
  | sub a b =>
    obtain ⟨a',ha⟩ := keep a (by simp [args])
    obtain ⟨b',hb⟩ := keep b (by simp [args])
    refine ⟨.sub a' b',rfl,?_,?_⟩
    · intro x h h'
      refine ⟨h',?_⟩
      exact h.2
    · intro x
      exact congrArg₂ (· - ·) (ha x) (hb x)
  | mul a b =>
    obtain ⟨a',ha⟩ := keep a (by simp [args])
    obtain ⟨b',hb⟩ := keep b (by simp [args])
    refine ⟨.mul a' b',rfl,?_,?_⟩
    · intro x h h'
      refine ⟨h',?_⟩
      exact Or.inl rfl
    · intro x
      exact congrArg₂ (· * ·) (ha x) (hb x)
  | div a b =>
    obtain ⟨a',ha⟩ := keep a (by simp [args])
    obtain ⟨b',hb⟩ := keep b (by simp [args])
    refine ⟨.div a' b',rfl,?_,?_⟩
    · intro x h h'
      refine ⟨h',?_⟩
      simpa only [Instruction.toGate,hb x] using h.2
    · intro x
      exact congrArg₂ (· / ·) (ha x) (hb x)
  | exp a =>
    obtain ⟨a',ha⟩ := keep a (by simp [args])
    refine ⟨.exp a',rfl,?_,?_⟩
    · intro x h h'
      refine ⟨h',?_⟩
      exact Or.inl rfl
    · intro x
      exact congrArg Real.exp (ha x)
  | log a =>
    obtain ⟨a',ha⟩ := keep a (by simp [args])
    refine ⟨.log a',rfl,?_,?_⟩
    · intro x h h'
      refine ⟨h',?_⟩
      simpa only [Instruction.toGate,ha x] using h.2
    · intro x
      exact congrArg Real.log (ha x)

theorem prune (P : Source X n) (S : Finset (Fin n)) :
    ∃ m : ℕ, ∃ Q : Source X m, m ≤ 2*P.toProgram.arithmeticCount + S.card ∧
      Q.toProgram.arithmeticCount ≤ P.toProgram.arithmeticCount ∧
      (∀ x, P.toProgram.StandardRegularAt x → Q.toProgram.StandardRegularAt x) ∧
      Keeps P Q S := by
  induction P with
  | empty => exact ⟨0,.empty,Nat.zero_le _,le_rfl,fun _ h => h,fun i => Fin.elim0 i⟩
  | @push n P g ih =>
    let T := Finset.univ.filter fun i : Fin n => i.succ ∈ S
    have ht : T.card ≤ (S.erase 0).card := by
      rw [← Finset.card_image_of_injective T (Fin.succ_injective n)]
      apply Finset.card_le_card
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i,(Finset.mem_filter.mp hi).2⟩
    have hcount : (P.push g).toProgram.arithmeticCount =
        P.toProgram.arithmeticCount + g.toGate.arithmeticCost := by
      simp only [Source.toProgram,Program.arithmeticCount]
    by_cases h : (0 : Fin (n+1)) ∈ S
    · obtain ⟨m,Q,hm,hq,hr,hk⟩ := ih (T ∪ args g)
      obtain ⟨t,htc,htr,hte⟩ := reroute (P:=P) (Q:=Q) g
        (fun i hi => hk i (Finset.mem_union_right _ hi))
      refine ⟨m+1,Q.push t,?_,?_,fun x hx => htr x hx (hr x hx.1),?_⟩
      · have h₁ := args_card g
        have h₂ := Finset.card_union_le T (args g)
        have h₃ := Finset.card_erase_add_one h
        omega
      · simp only [Source.toProgram,Program.arithmeticCount]
        omega
      · intro i
        refine Fin.cases (fun _ => ⟨0,hte⟩) (fun j hj => ?_) i
        obtain ⟨r,hr⟩ := hk j (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))
        exact ⟨r.succ,hr⟩
    · obtain ⟨m,Q,hm,hq,hr,hk⟩ := ih T
      have ht' := Finset.card_le_card (Finset.erase_subset (a:=0) S)
      refine ⟨m,Q,by omega,by omega,fun x hx => hr x hx.1,?_⟩
      intro i
      refine Fin.cases (fun hi => (h hi).elim) (fun j hj => ?_) i
      exact hk j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)

theorem prune_outputs [Fintype O] (P : Source X n) (out : O → Fin n) :
    ∃ (m : ℕ) (Q : Source X m) (port : O → Fin m),
      m ≤ 2*P.toProgram.arithmeticCount + Fintype.card O ∧
      Q.toProgram.arithmeticCount ≤ P.toProgram.arithmeticCount ∧
      (∀ x, P.toProgram.StandardRegularAt x → Q.toProgram.StandardRegularAt x) ∧
      ∀ x o, Q.toProgram.eval x (port o) = P.toProgram.eval x (out o) := by
  obtain ⟨m,Q,hm,hq,hr,hk⟩ := prune P (Finset.univ.image out)
  choose port hp using fun o => hk (out o) (Finset.mem_image_of_mem out (Finset.mem_univ _))
  exact ⟨m,Q,port,hm.trans (Nat.add_le_add_left Finset.card_image_le _),hq,hr,fun x o => hp o x⟩

end MatrixComplexity.CircuitTopology
