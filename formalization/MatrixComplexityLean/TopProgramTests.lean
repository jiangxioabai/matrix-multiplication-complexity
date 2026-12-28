import MatrixComplexityLean.TopDecision

/-! # Reading a bank of signs and continuing on the resulting branch -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]

open ReverseCompiler
variable {n m s c s' c' : ℕ} {b : Bool} {D : Set (Data X)} {F : Data X → Data Y}
  {P : Program X n} {ts : List (PathTest n)}

def Known {Z : Type} (D : Set (Data X)) (f : Data X → Z) :=
  ∀ x ∈ D, ∀ y ∈ D, f x = f y

theorem Known.constant {Z : Type} {f : Data X → Z} (h : Known D f) {x : Data X} (hx : x ∈ D) :
    ∀ z ∈ D, f z = f x := fun _ hz => h _ hz _ hx

theorem Known.mono {Z : Type} {f : Data X → Z} (h : Known D f) {U : Set (Data X)} (hu : U ⊆ D) :
    Known U f := fun _ ha _ hb => h _ (hu ha) _ (hu hb)

theorem Leaves.of_known (h : Known D F) : Leaves b D F P ts s c := by
  by_cases hn : D.Nonempty
  · obtain ⟨x,hx⟩ := hn
    exact Leaves.constant _ (h.constant hx)
  · exact Leaves.constant 0 (fun _ hx => (hn ⟨_,hx⟩).elim)

/-- A prefix may contain divisions if it is valid on the current branch. -/
def Stage (b : Bool) (D : Set (Data X)) (v : Data X → Data I) (s : ℕ) :=
  ∃ C : Code X I, C.arithmeticCount ≤ s ∧ (b = true → IsRationalProgram C.program) ∧
    ∀ x ∈ D, C.RegularAt x ∧ C.value x = v x

theorem stage_of_computes {v : Data X → Data I} (h : Computes b D v s) : Stage b D v s := by
  obtain ⟨C,hs,hp,hv⟩ := h
  refine ⟨C,hs,fun hb => ?_,hv⟩
  have he {k} (Q : Program X k) (hq : Q.DivisionFree) : IsRationalProgram Q := by
    induction Q with
    | empty => trivial
    | push Q g ih =>
      refine ⟨ih hq.1,?_⟩
      cases g
      case binary op a b => exact Or.inl hq.2
      all_goals exact hq.2
  exact he _ (hp hb)

theorem df_stage {v : Data X → Data I} (h : DF v s) : Stage b D v s := by
  cases b
  · exact stage_of_computes (h.asEAC D)
  · exact stage_of_computes (h.restrict (subset_univ _))

theorem Algorithm.stage {v : Data X → Data I} (h : Stage b D v s)
    (hc : ∀ {k} (U : Program X k) (l : List (PathTest k)) (f : I → Fin k),
      (∀ x ∈ D, ∀ i, U.eval x (f i) = v x i) → Leaves b D F U l s' c) :
    Algorithm b D F (s+s') c := by
  obtain ⟨C,hs,hp,hv⟩ := h
  intro n P ts
  apply Leaves.mono (s := C.program.arithmeticCount+s') (c := c) _ (Nat.add_le_add_right hs _) le_rfl
  apply prepend_program C.program hp (fun _ hx => (hv _ hx).1)
  intro k U l f he
  exact hc U l (f ∘ C.port) (fun x hx i => (he x hx _).trans (congrFun (hv x hx).2 i))

theorem Algorithm.output [Fintype Y] (h : Stage b D F s) : Algorithm b D F s 0 := by
  refine Algorithm.stage (s' := 0) h ?_
  intro k U l f he
  exact Leaves.finish (fun i => .inr (f i)) he

def sign (x : ℝ) : Ordering :=
  if x < 0 then .lt else if x = 0 then .eq else .gt

def signOf : PathSign → Ordering
  | .negative => .lt
  | .zero => .eq
  | .positive => .gt

theorem sign_case {x : ℝ} (k : PathSign) (h : k.holds x) :
    sign x = signOf k := by
  cases k <;> simp only [PathSign.holds] at h <;> unfold sign <;> split_ifs <;> first | rfl | linarith

theorem Leaves.ask (a b' : Fin n) {f : Data X → ℝ}
    (hf : ∀ x ∈ D, P.eval x a - P.eval x b' = f x)
    (h : ∀ U ⊆ D, Known U (fun x => sign (f x)) →
      ∀ l, Leaves b U F P l s c) : Leaves b D F P ts s (c+1) := by
  apply Leaves.compare a b'
  intro k
  apply h _ (fun _ hx => hx.1)
  intro x hx y hy
  dsimp only
  rw [← hf _ hx.1,← hf _ hy.1,sign_case k hx.2,sign_case k hy.2]

theorem Leaves.bank {u : Data X → Data I} (a b' : I → Fin n)
    (hu : ∀ x ∈ D, ∀ i, P.eval x (a i) - P.eval x (b' i) = u x i)
    (h : ∀ U ⊆ D, Known U (fun x => sign ∘ u x) → Algorithm b U F s c) :
    Leaves b D F P ts s (c+Fintype.card I) := by
  classical
  have run (B : Finset I) (V : Set (Data X)) (hv : V ⊆ D)
      (hh : ∀ i ∉ B, Known V (fun x => sign (u x i))) (l : List (PathTest n)) :
      Leaves b V F P l s (c+B.card) := by
    induction B using Finset.induction_on generalizing V l with
    | empty =>
      exact h V hv (fun _ hx _ hy => funext fun i => hh i (by simp) _ hx _ hy) P l
    | @insert i B hi ih =>
      rw [Finset.card_insert_of_notMem hi,← add_assoc]
      apply Leaves.ask (a i) (b' i) (f := fun x => u x i) (fun x hx => hu x (hv hx) i)
      intro U hs hi' l'
      refine ih U (hs.trans hv) ?_ l'
      intro j hj
      by_cases he : j = i
      · subst j; exact hi'
      · exact (hh j (by simp [he,hj])).mono hs
  exact run Finset.univ D (Subset.rfl) (by simp) _

theorem Algorithm.bank {u : Data X → Data I} (hu : Stage b D u s)
    (h : ∀ U ⊆ D, Known U (fun x => sign ∘ u x) → Algorithm b U F s' c) :
    Algorithm b D F (s+s') (c+Fintype.card I) := by
  apply Algorithm.stage hu
  intro k Q ts f hf
  rw [← zero_add s']
  apply Leaves.step (P := Q) (s := s') (.constant 0) (fun _ => trivial) (fun _ _ hx => ⟨hx,trivial⟩)
  apply Leaves.bank (fun i => (f i).succ) (fun _ => 0) _ h
  intro x hx i
  change (Q.push (.constant 0)).eval x (f i).succ - _ = _
  have he := hf x hx i
  simp [Program.eval,Program.runWith,Gate.runWith] at he ⊢
  exact he

end MatrixComplexity.BatchedTop1
