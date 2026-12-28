import MatrixComplexityLean.HigherInputs
import MatrixComplexityLean.CircuitGradientRank

/-! # Straight-line programs counting only nonscalar multiplications -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


namespace Nonscalar

abbrev Val (X : Type) := Data X → ℝ
abbrev Space (X : Type) := Submodule ℝ (Val X)

def sources (X : Type) : Space X :=
  Submodule.span ℝ {f | (∃ i, f = fun x => x i) ∨ (∃ c, f = fun _ => c)}

def joinOne (U : Space X) (f : Val X) := U ⊔ Submodule.span ℝ {f}

inductive Plan : ℕ → Space X → Prop
  | start : Plan 0 (sources X)
  | step {s U} {f g : Val X} : Plan s U → f ∈ U → g ∈ U → Plan (s+1) (joinOne U (f*g))
  | weaken {s t U} : Plan s U → s ≤ t → Plan t U

def Produces (f : Data X → Data I) (s : ℕ) :=
  ∃ U, Plan s U ∧ ∀ i, (fun x => f x i) ∈ U

def mu (f : Data X → Data I) := sInf {s | Produces f s}

theorem Produces.bound {f : Data X → Data I} (h : Produces f s) : mu f ≤ s :=
  csInf_le (s:={s | Produces f s}) (OrderBot.bddBelow _) h

theorem Produces.minimal {f : Data X → Data I} (h : Produces f s) : Produces f (mu f) :=
  csInf_mem (s:={s | Produces f s}) ⟨s,h⟩

variable {U V W : Space X} {f g : Val X} {t : ℕ}

theorem sub_join (U : Space X) (g : Val X) : U ≤ joinOne U g := le_sup_left
theorem last_mem (U : Space X) (g : Val X) : g ∈ joinOne U g :=
  (le_sup_right : Submodule.span ℝ {g} ≤ joinOne U g) (Submodule.mem_span_singleton_self g)

theorem decompose (h : g ∈ joinOne U f) : ∃ y ∈ U, ∃ c : ℝ, y + c • f = g := by
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨y,hy,c,he⟩

theorem Plan.base (h : Plan s U) : sources X ≤ U := by
  induction h with
  | start => exact le_rfl
  | step _ _ _ ih => exact ih.trans (sub_join _ _)
  | weaken _ _ ih => exact ih

theorem Plan.coord (h : Plan s U) (i : X) : (fun x => x i) ∈ U :=
  h.base (Submodule.subset_span (show (fun x : Data X => x i) ∈
    {f : Val X | (∃ i, f = fun x => x i) ∨ (∃ c, f = fun _ => c)} from Or.inl ⟨i,rfl⟩))

theorem Plan.const (h : Plan s U) (c : ℝ) : (fun _ => c) ∈ U := by
  apply h.base
  exact Submodule.subset_span (show (fun _ : Data X => c) ∈
    {f : Val X | (∃ i, f = fun x => x i) ∨ (∃ c, f = fun _ => c)} from Or.inr ⟨c,rfl⟩)

theorem Plan.products (h : Plan s U) (S : Finset I) (A B : I → Val X)
    (ha : ∀ i, A i ∈ U) (hb : ∀ i, B i ∈ U) :
    ∃ W, Plan (s+S.card) W ∧ U ≤ W ∧ ∀ i ∈ S, A i * B i ∈ W := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨U,by simpa using h,le_rfl,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨V,hv,hu,hh⟩ := ih
    rw [Finset.card_insert_of_notMem hi,← Nat.add_assoc]
    refine ⟨_,hv.step (hu (ha i)) (hu (hb i)),hu.trans (sub_join _ _),?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk'
    · exact last_mem _ _
    · exact sub_join _ _ (hh k hk')

theorem Plan.replay {Y : Type} {T : Space Y} (p : Plan s U) (q : Plan t T)
    (v : Data Y → Data X) (hv : ∀ i, (fun x => v x i) ∈ T) :
    ∃ W, Plan (t+s) W ∧ T ≤ W ∧ ∀ f ∈ U, (fun x => f (v x)) ∈ W := by
  induction p with
  | start =>
    refine ⟨T,q,le_rfl,?_⟩
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f h =>
      rcases h with ⟨i,rfl⟩|⟨c,rfl⟩
      · exact hv i
      · exact q.const c
    | zero => exact T.zero_mem
    | add _ _ _ _ ih ig => exact T.add_mem ih ig
    | smul c _ _ ih => exact T.smul_mem c ih
  | @step s U f g h hf hg ih =>
    obtain ⟨W,hw,ht,hh⟩ := ih
    rw [← Nat.add_assoc]
    refine ⟨_,hw.step (hh _ hf) (hh _ hg),ht.trans (sub_join _ _),?_⟩
    intro m hm
    obtain ⟨y,hy,c,rfl⟩ := decompose hm
    exact Submodule.add_mem _ (sub_join _ _ (hh _ hy))
      (Submodule.smul_mem _ c (last_mem _ _))
  | weaken _ he ih =>
    obtain ⟨W,hw,ht,hh⟩ := ih
    exact ⟨W,hw.weaken (Nat.add_le_add_left he t),ht,hh⟩

theorem program_plan (P : Program X s) (h : P.DivisionFree) :
    ∃ U, Plan P.arithmeticCount U ∧ ∀ i, (fun x => P.eval x i) ∈ U := by
  induction P with
  | empty => exact ⟨_,Plan.start,fun i => Fin.elim0 i⟩
  | @push s P g ih =>
    obtain ⟨U,hu,hr⟩ := ih h.1
    have hl : ∃ W, Plan (P.arithmeticCount+g.arithmeticCost) W ∧ U ≤ W ∧
        (fun x => (P.push g).eval x 0) ∈ W := by
      have h₀ := hu.weaken (Nat.le_add_right P.arithmeticCount g.arithmeticCost)
      simp only [Program.eval,Program.runWith,Fin.cons_zero]
      cases g with
      | constant c => exact ⟨_,h₀,le_rfl,hu.const c⟩
      | input i => exact ⟨_,h₀,le_rfl,hu.coord i⟩
      | add i j => exact ⟨_,h₀,le_rfl,U.add_mem (hr i) (hr j)⟩
      | sub i j => exact ⟨_,h₀,le_rfl,U.sub_mem (hr i) (hr j)⟩
      | unary => exact h.2.elim
      | binary op i j =>
        have hop : op = Binary.mul := h.2
        subst op
        exact ⟨_,hu.step (hr i) (hr j),sub_join _ _,last_mem _ _⟩
    obtain ⟨W,hw,hle,hg⟩ := hl
    refine ⟨_,hw,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact hg
    | succ k =>
      simp only [Program.eval,Program.runWith,Fin.cons_succ]
      exact hle (hr k)

theorem of_df {F : Data X → Data I} (h : DF F s) : Produces F s := by
  obtain ⟨P,hw,hp,hh⟩ := h
  obtain ⟨U,hu,hv⟩ := program_plan P.program (hp rfl)
  refine ⟨U,hu.weaken hw,fun i => ?_⟩
  rw [show F = P.value from funext fun x => (hh x trivial).2.symm]
  exact hv (P.port i)

end Nonscalar

end MatrixComplexity.TensorAttention
