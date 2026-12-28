import MatrixComplexityLean.TrafficModel

/-! # Composing oblivious schedules, with constants available at no traffic cost -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {q : Task X O} {S R W : State X O}

variable {A B C D E : Set (Scalar X)} {f g u : Scalar X}

def Ready (S : State X O) (A : Set (Scalar X)) := ∀ f ∈ A, Available S.slow f

theorem available_mono (h : Available A f) (he : A ⊆ B) : Available B f :=
  h.imp_left (@he _)

theorem Ready.lower (h : Ready S A) (he : B ⊆ A) : Ready S B := fun f hf => h _ (he hf)

theorem Ready.union (h : Ready S A) (he : Ready S B) : Ready S (A ∪ B) := by
  rintro f (hf|hf)
  · exact h _ hf
  · exact he _ hf

theorem Run.retained (h : Run q S R t) : S.slow ⊆ R.slow ∧ S.done ⊆ R.done := by
  induction h with
  | nil => exact ⟨Subset.rfl,Subset.rfl⟩
  | snoc _ g ih =>
    cases g with
    | store => exact ⟨ih.1.trans (subset_insert _ _),ih.2.trans subset_union_left⟩
    | _ => exact ih

theorem Ready.extend (h : Ready S A) (he : Run q S R t) : Ready R A :=
  fun _ hf => available_mono (h _ hf) he.retained.1

def Job (q : Task X O) (A B : Set (Scalar X)) (t : ℕ) :=
  ∀ S, Ready S A → ∃ R k, k ≤ t ∧ Run q S R k ∧ Ready R B

theorem Job.view (h : Job q A B t)
    (hh : ∀ (R : State X O), Ready R B → Ready R C) : Job q A C t := by
  intro S hS
  obtain ⟨R,k,hk,hr,hb⟩ := h S hS
  exact ⟨R,k,hk,hr,hh _ hb⟩

theorem Job.relax (h : Job q A B t) (he : A ⊆ C) (hb : D ⊆ B) (ht : t ≤ s) :
    Job q C D s := by
  intro S hS
  obtain ⟨R,k,hk,hr,hb'⟩ := h S (hS.lower he)
  exact ⟨R,k,hk.trans ht,hr,hb'.lower hb⟩

theorem Job.free (h : ∀ (S : State X O), Ready S A → Ready S B) : Job q A B 0 :=
  fun S hs => ⟨S,0,le_rfl,.nil,h _ hs⟩

theorem Job.seq (h : Job q A B s) (g : Job q (A ∪ B) C t) : Job q A C (s+t) := by
  intro S hS
  obtain ⟨R,l,hl,hr,hb⟩ := h S hS
  obtain ⟨W,k,hk,hw,hc⟩ := g R ((hS.extend hr).union hb)
  exact ⟨W,l+k,Nat.add_le_add hl hk,hr.trans hw,hc⟩

theorem Job.keep (h : Job q A B t) : Job q A (A ∪ B) t := by
  intro S hS
  obtain ⟨R,k,hk,hr,hb⟩ := h S hS
  exact ⟨R,k,hk,hr,(hS.extend hr).union hb⟩

theorem Job.both (h : Job q A B s) (g : Job q A C t) : Job q A (B ∪ C) (s+t) := by
  intro S hS
  obtain ⟨R,l,hl,hr,hb⟩ := h S hS
  obtain ⟨W,k,hk,hw,hc⟩ := g R (hS.extend hr)
  exact ⟨W,l+k,Nat.add_le_add hl hk,hr.trans hw,(hb.extend hw).union hc⟩

theorem Job.family [Fintype I] {B : I → Set (Scalar X)}
    (h : ∀ i, Job q A (B i) t) : Job q A (⋃ i, B i) (Fintype.card I * t) := by
  suffices ∀ U : Finset I, Job q A (⋃ i ∈ U, B i) (U.card*t) by simpa using this Finset.univ
  intro U
  induction U using Finset.induction_on with
  | empty => simp; exact .free fun _ _ _ hf => False.elim hf
  | @insert i U hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
    simpa [union_comm] using ih.both (h i)

theorem Job.unit (h : B ⊆ A) : Job q A B 0 := .free (fun _ hs => hs.lower h)

theorem ready_initial : Ready (initial X O) (range coord) := fun _ hf => Or.inl hf

end MatrixComplexity.Communication
