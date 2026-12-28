import MatrixComplexityLean.GateStationarity
import MatrixComplexityLean.PrecisionModel

/-! # Oblivious real-word schedules with unbounded slow storage -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

/-- Word identities use their functions of the original input. The set
stores one representative of equal functions. Multiple references to a
word can use the same register. Every slow write uses a fresh address,
so a destructive overwrite is represented by changing later references.
The history is an observation for proofs and cannot be read by a gate. -/
structure State (X O : Type) where
  fast : Set (Scalar X)
  slow : Set (Scalar X)
  done : Set O
  history : Set (Scalar X)

def coord (i : X) : Scalar X := fun x => x i
def initial (X O : Type) : State X O := ⟨∅,range coord,∅,range coord⟩

def Small (S : Set X) (n : ℕ) := ∃ F : Finset X, S ⊆ F ∧ F.card ≤ n

namespace Small
variable {S R : Set X}

theorem mono (h : Small S n) (h₁ : R ⊆ S) (h₂ : n ≤ m) : Small R m := by
  obtain ⟨F,hF,h⟩ := h
  exact ⟨F,h₁.trans hF,h.trans h₂⟩

theorem empty (n : ℕ) : Small (∅ : Set X) n := ⟨∅,empty_subset _,by simp⟩

theorem insert (h : Small S n) (x : X) : Small (insert x S) (n+1) := by
  obtain ⟨F,hF,h⟩ := h
  exact ⟨Insert.insert x F,by simpa using (Set.insert_subset_insert (a:=x) hF),
    (Finset.card_insert_le x F).trans (Nat.succ_le_succ h)⟩

theorem union (h : Small S n) (g : Small R m) : Small (S ∪ R) (n+m) := by
  obtain ⟨F,hF,h⟩ := h
  obtain ⟨G,hG,g⟩ := g
  exact ⟨F ∪ G,by simpa using union_subset_union hF hG,
    (Finset.card_union_le _ _).trans (Nat.add_le_add h g)⟩

theorem image (h : Small S n) (f : X → Y) : Small (f '' S) n := by
  obtain ⟨F,hF,h⟩ := h
  exact ⟨F.image f,by simpa using Set.image_mono (f:=f) hF,Finset.card_image_le.trans h⟩

theorem range [Fintype I] (f : I → X) : Small (Set.range f) (Fintype.card I) :=
  ⟨Finset.univ.image f,by simp,Finset.card_image_le.trans (by simp)⟩

theorem card [Fintype X] (h : Small (Set.univ : Set X) n) : Fintype.card X ≤ n := by
  obtain ⟨F,hF,h⟩ := h
  rwa [show F = Finset.univ from Finset.eq_univ_of_forall fun x => hF (mem_univ x),
    Finset.card_univ] at h

end Small

def Available (A : Set (Scalar X)) (f : Scalar X) :=
  f ∈ A ∨ ∃ c : ℝ, f = fun _ => c

/-- Gate operands are registers or hardwired real scalars. -/
inductive GateOp (U : Set (Data X)) (A : Set (Scalar X)) : Scalar X → Prop
  | copy {f} (hf : Available A f) : GateOp U A f
  | add {f g} (hf : Available A f) (hg : Available A g) : GateOp U A (f+g)
  | sub {f g} (hf : Available A f) (hg : Available A g) : GateOp U A (f-g)
  | mul {f g} (hf : Available A f) (hg : Available A g) : GateOp U A (f*g)
  | div {f g} (hf : Available A f) (hg : Available A g) (h : ∀ x ∈ U, g x ≠ 0) :
      GateOp U A (f/g)
  | exp {f} (hf : Available A f) : GateOp U A (fun x => Real.exp (f x))
  | log {f} (hf : Available A f) (h : ∀ x ∈ U, 0 < f x) : GateOp U A (fun x => Real.log (f x))

structure Task (X O : Type) where
  mem : ℕ
  domain : Set (Data X)
  result : Data X → Data O

def State.keep (a : State X O) (R : Set (Scalar X)) := { a with fast := R }
def State.record (a : State X O) (f : Scalar X) (R : Set (Scalar X)) :=
  { a with fast := R, history := insert f a.history }
def State.write (a : State X O) (f : Scalar X) (P : Set O) :=
  { a with slow := insert f a.slow, done := a.done ∪ P }

inductive Move (q : Task X O) (a : State X O) : State X O → ℕ → Prop
  | drop {R} (h : R ⊆ a.fast) : Move q a (a.keep R) 0
  | read {f R} (hf : f ∈ a.slow) (hi : R ⊆ insert f a.fast) (hs : Small R q.mem) :
      Move q a (a.keep R) 1
  | gate {f R} (hf : GateOp q.domain a.fast f) (hi : R ⊆ insert f a.fast) (hs : Small R q.mem) :
      Move q a (a.record f R) 0
  | store {f P} (hf : f ∈ a.fast) (hs : Small P 1)
      (he : ∀ j ∈ P, ∀ x ∈ q.domain, f x = q.result x j) : Move q a (a.write f P) 1

inductive Run (q : Task X O) (a : State X O) : State X O → ℕ → Prop
  | nil : Run q a a 0
  | snoc {b c : State X O} {s t : ℕ} (h : Run q a b s) (g : Move q b c t) : Run q a c (s+t)

def ComputesIO (q : Task X O) (T : ℕ) :=
  ∃ a t, Run q (initial X O) a t ∧ a.done = univ ∧ t ≤ T

def cost (q : Task X O) := sInf {T | ComputesIO q T}
def AdmissibleMemory (M : ℕ) := 2 ≤ M

variable {q : Task X O} {S R W : State X O}

theorem Run.trans (h : Run q S R s) (g : Run q R W t) : Run q S W (s+t) := by
  induction g with
  | nil => exact h
  | snoc _ m ih => rw [← add_assoc]; exact ih.snoc m

theorem Move.work (h : Move q S R t) : t ≤ 1 := by cases h <;> decide

theorem Run.space (h : Run q S R s) (hS : Small S.fast q.mem) : Small R.fast q.mem := by
  induction h with
  | nil => exact hS
  | snoc _ g ih =>
    cases g with
    | drop h => exact ih.mono h le_rfl
    | read _ _ h | gate _ _ h => exact h
    | store => exact ih

theorem Run.outputs (h : Run q (initial X O) R s) : Small R.done s := by
  induction h with
  | nil => exact Small.empty _
  | snoc _ g ih =>
    cases g with
    | store _ hs => exact ih.union hs
    | read => exact ih.mono Subset.rfl (Nat.le_succ _)
    | _ => exact ih

theorem ComputesIO.writes [Fintype O] (h : ComputesIO q T) : Fintype.card O ≤ T := by
  obtain ⟨_,_,hr,he,h⟩ := h
  exact (Small.card (he ▸ hr.outputs)).trans h

theorem ComputesIO.bound (h : ComputesIO q T) : cost q ≤ T :=
  csInf_le (s:={t | ComputesIO q t}) (OrderBot.bddBelow _) h

theorem ComputesIO.minimum (h : ComputesIO q T) : ComputesIO q (cost q) :=
  csInf_mem (s:={t | ComputesIO q t}) ⟨_,h⟩

end MatrixComplexity.Communication
