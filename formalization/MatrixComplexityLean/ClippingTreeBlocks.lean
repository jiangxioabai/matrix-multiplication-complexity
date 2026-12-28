import MatrixComplexityLean.ClippingCosts

/-!
# Composing real tree computations on named registers

A block can be followed by any legal tree using its result and any
previously available wires. Each composition adds just its own cost.
All changes of port names are free, even for repeated input coordinates.
-/

noncomputable section

namespace MatrixComplexity.PerExampleGradientClipping

open CircuitWork Set MatrixProductVerification.AnalyticRank
open ClippingDecisionTree

variable {X Y I J R K : Type} {n s t : ℕ}

def HistoryTree (X : Type) (n : ℕ) (f : Data (Fin n) → Data Y) (s : ℕ) : Prop :=
  ∃ T : ClippingDecisionTree X Y n, T.maximumCost ≤ s ∧
    ∀ z h, T.eval z h = some (f h)

def Block (F : Data I → Data J) (s : ℕ) : Prop :=
  ∀ (X Y R : Type) (i : I → R) (G : Data R → Data J → Data Y) (t : ℕ),
    (∀ (m : ℕ) (r : R → Fin m) (j : J → Fin m),
      HistoryTree X m (fun h => G (h ∘ r) (h ∘ j)) t) →
    ∀ (n : ℕ) (r : R → Fin n), HistoryTree X n (fun h => G (h ∘ r) (F (h ∘ r ∘ i))) (s+t)

variable {F : Data I → Data J} {F' : Data I → Data J} {H : Data J → Data K}

theorem Block.mono (hf : Block F s) (hw : s ≤ t) : Block F t := by
  intro X Y R i G u h n r
  obtain ⟨T,hs,hv⟩ := hf X Y R i G u h n r
  exact ⟨T,hs.trans (Nat.add_le_add_right hw _),hv⟩

theorem Block.congr (hf : Block F s) (he : ∀ z j, F z j = F' z j) : Block F' s := by
  rwa [← show F = F' from funext (fun z => funext (he z))]

theorem Block.read (ρ : J → I) : Block (fun z j => z (ρ j)) 0 := by
  intro X Y R i G t h n r
  rw [zero_add]
  exact h n r (r ∘ i ∘ ρ)

theorem Block.thenDo (hf : Block F s) (hh : Block H t) :
    Block (fun x => H (F x)) (s+t) := by
  intro X Y R i G u h
  rw [Nat.add_assoc]
  apply hf X Y R i (fun z y => G z (H y))
  intro m r j
  have hb := hh X Y (R ⊕ J) Sum.inr (fun z k => G (z ∘ Sum.inl) k) u
    (fun l w k => h l (w ∘ Sum.inl) k) m (Sum.elim r j)
  exact hb

theorem Block.view (hf : Block F s) (ρ : K → J) :
    Block (fun x k => F x (ρ k)) s := by
  simpa only [add_zero] using hf.thenDo (Block.read ρ)

theorem Block.pair {G : Data I → Data K} (hf : Block F s) (hg : Block G t) :
    Block (fun z => Sum.elim (F z) (G z)) (s+t) := by
  intro X Y R i P u h
  rw [Nat.add_assoc]
  apply hf X Y R i (fun z y => P z (Sum.elim y (G (z ∘ i))))
  intro m r j
  apply hg X Y (R ⊕ J) (Sum.inl ∘ i)
    (fun z k => P (z ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr) k)) u _ m (Sum.elim r j)
  intro l w k
  obtain ⟨T,ht,hv⟩ := h l (w ∘ Sum.inl) (Sum.elim (w ∘ Sum.inr) k)
  refine ⟨T,ht,?_⟩
  intro x z
  rw [hv]
  have he : z ∘ Sum.elim (w ∘ Sum.inr) k = Sum.elim ((z ∘ w) ∘ Sum.inr) (z ∘ k) := by
    funext p; cases p <;> rfl
  exact congrArg (fun y => some (P (z ∘ w ∘ Sum.inl) y)) he

theorem Block.keep (hf : Block F s) : Block (fun z => Sum.elim z (F z)) s := by
  simpa only [zero_add,id_eq] using (Block.read (id : I → I)).pair hf

theorem eval_step (g : ClippingInstruction X n) (T : ClippingDecisionTree X Y (n+1))
    (z : Data X) (h : Data (Fin n)) (hd : g.DefinedAt h) :
    (step g T).eval z h = T.eval z (Fin.cons (g.value z h) h) := by
  simp only [eval,run,if_pos hd]

theorem eval_compare (a b : Fin n) (next : ClippingComparison → ClippingDecisionTree X Y n)
    (z : Data X) (h : Data (Fin n)) :
    (compare a b next).eval z h = (next (clipSign (h a-h b))).eval z h := by
  rw [eval,run]
  change ((run (next (clipSign (h a - h b))) z h).map
    (fun r => (clipSign (h a-h b)::r.1,r.2))).map Prod.snd = _
  rw [eval]
  cases (run (next (clipSign (h a - h b))) z h) <;> rfl

private theorem load {k : ℕ} (p : Fin k → X) (T : ClippingDecisionTree X Y k) :
    ∃ S : ClippingDecisionTree X Y 0, S.maximumCost ≤ T.maximumCost ∧
      ∀ z, S.eval z Fin.elim0 = T.eval z (z ∘ p) := by
  induction k with
  | zero =>
    exact ⟨T,le_rfl,fun z => congrArg (T.eval z) (funext fun i => Fin.elim0 i)⟩
  | succ k ih =>
    obtain ⟨S,hs,he⟩ := ih (fun i => p i.succ) (.step (.input (p 0)) T)
    refine ⟨S,hs.trans ?_,?_⟩
    · change 0 + T.maximumCost ≤ _
      omega
    · intro z
      rw [he,eval_step (.input (p 0)) T _ _ trivial]
      apply congrArg (T.eval z)
      funext i; refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · simp

theorem Block.solves [Fintype I] (hf : Block F s) : Solves univ F s := by
  let e := Fintype.equivFin I
  obtain ⟨T,hw,hv⟩ := hf I J I id (fun _ y => y) 0
    (fun _ _ j => ⟨.finish j,le_rfl,fun _ _ => rfl⟩) _ e
  obtain ⟨S,hs,he⟩ := load e.symm T
  refine ⟨S,hs.trans hw,?_⟩
  intro z _
  rw [he,hv]
  simp [Function.comp_def]

theorem Block.scalar (f : Data I → ℝ) (s : ℕ)
    (h : ∀ {X : Type} {n : ℕ} (r : I → Fin n), ∃ g : ClippingInstruction X n, g.cost ≤ s ∧
      (∀ z, g.DefinedAt z) ∧ ∀ x z, g.value x z = f (z ∘ r)) :
    Block (fun z (_ : Unit) => f z) s := by
  intro X Y R i G t hG n r
  obtain ⟨g,hw,hd,hv⟩ := h (X := X) (r ∘ i)
  obtain ⟨T,ht,he⟩ := hG (n+1) (Fin.succ ∘ r) (fun _ => 0)
  refine ⟨.step g T,Nat.add_le_add hw ht,?_⟩
  intro x z
  rw [eval_step _ _ _ _ (hd z),he]
  simp [Function.comp_def,hv]

def gateValue (g : Gate I n) (z : Data (I ⊕ Fin n)) :=
  g.runWith id (z ∘ Sum.inl) (· + ·) (· - ·) Unary.value Binary.value (z ∘ Sum.inr)

theorem Block.gate (g : Gate I n) (h : g.DivisionFree) :
    Block (fun z (_ : Unit) => gateValue g z) g.arithmeticCost := by
  cases g with
  | constant a =>
    exact Block.scalar _ _ (fun _ => ⟨.constant a,le_rfl,fun _ => trivial,fun _ _ => rfl⟩)
  | input a => exact Block.read (fun _ => Sum.inl a)
  | add a b =>
    exact Block.scalar _ _ (fun r =>
      ⟨.add (r (.inr a)) (r (.inr b)),le_rfl,fun _ => trivial,fun _ _ => rfl⟩)
  | sub a b =>
    exact Block.scalar _ _ (fun r =>
      ⟨.sub (r (.inr a)) (r (.inr b)),le_rfl,fun _ => trivial,fun _ _ => rfl⟩)
  | unary => exact False.elim h
  | binary op a b =>
    obtain rfl : op = Binary.mul := h
    exact Block.scalar _ _ (fun r =>
      ⟨.mul (r (.inr a)) (r (.inr b)),le_rfl,fun _ => trivial,fun _ _ => rfl⟩)

theorem Block.program (P : Program I n) (h : P.DivisionFree) : Block P.eval P.arithmeticCount := by
  induction P with
  | empty =>
    exact (Block.read (I := I) (J := Fin 0) Fin.elim0).congr (fun _ i => Fin.elim0 i)
  | @push n prev g ih =>
    have hw := (ih h.1).keep.thenDo (Block.gate g h.2).keep
    apply (hw.view (Fin.cons (α := fun _ => (I ⊕ Fin n) ⊕ Unit) (.inr ())
      (fun i => .inl (.inr i)))).congr
    intro z i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp only [Program.eval,Program.runWith,Fin.cons_succ,Sum.elim_inl,Sum.elim_inr]

theorem Block.df (h : DF F s) : Block F s := by
  obtain ⟨c,hw,hd,hv⟩ := h
  exact (((Block.program _ (hd rfl)).view c.port).mono hw).congr
    (fun z j => congrFun (hv z trivial).2 j)

end MatrixComplexity.PerExampleGradientClipping
