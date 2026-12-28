import MatrixComplexityLean.TrafficModel

/-! # Cutting an arbitrary oblivious trace into short phases -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {q : Task X O} {S R W : State X O}

theorem Run.split (h : Run q S R t) (hk : k ≤ t) :
    ∃ A, Run q S A k ∧ Run q A R (t-k) := by
  induction h with
  | nil => obtain rfl := Nat.eq_zero_of_le_zero hk; exact ⟨S,.nil,.nil⟩
  | @snoc A B s t h g ih =>
    by_cases he : k ≤ s
    · obtain ⟨C,hc,hr⟩ := ih he
      exact ⟨C,hc,by rw [show s+t-k=s-k+t by omega]; exact hr.snoc g⟩
    · have ht := g.work
      have he : k=s+t := by omega
      subst k
      exact ⟨B,h.snoc g,by rw [Nat.sub_self]; exact .nil⟩

structure Sound (q : Task X O) (S : State X O) : Prop where
  fast : Small S.fast q.mem
  memory : S.fast ∪ S.slow ⊆ S.history
  result : ∀ i ∈ S.done, ∃ f ∈ S.slow, ∀ x ∈ q.domain, f x = q.result x i

theorem initial_sound (q : Task X O) : Sound q (initial X O) :=
  ⟨Small.empty _,by simp [initial],by simp [initial]⟩

theorem Move.sound (g : Move q S R t) (h : Sound q S) : Sound q R := by
  have hm := h.memory
  refine ⟨(Run.snoc .nil g).space h.fast,?_,?_⟩
  · cases g <;> simp only [State.keep,State.record,State.write] <;> grind
  · intro i hi
    cases g with
    | store hf hs he =>
      rcases hi with hi|hi
      · obtain ⟨f,hf,he⟩ := h.result i hi
        exact ⟨f,Or.inr hf,he⟩
      · exact ⟨_,Or.inl rfl,he i hi⟩
    | _ => exact h.result _ hi

theorem Run.sound (h : Run q S R t) (hs : Sound q S) : Sound q R := by
  induction h with
  | nil => exact hs
  | snoc _ g ih => exact g.sound ih

def Generated (U : Set (Data X)) (A : Set (Scalar X)) : Set (Scalar X) := fun f =>
  ∀ P : Scalar X → Prop, (∀ g ∈ A, P g) →
    (∀ {B g}, GateOp U B g → (∀ u ∈ B, P u) → P g) → P f

theorem Generated.base {U : Set (Data X)} {A : Set (Scalar X)} {f : Scalar X} (hf : f ∈ A) :
    Generated U A f := fun _ h _ => h _ hf

theorem Generated.weaken {U : Set (Data X)} {A B : Set (Scalar X)} (h : A ⊆ B) :
    Generated U A ⊆ Generated U B :=
  fun _ hf P g a => hf P (fun u hu => g u (h hu)) a

theorem Generated.gate {U : Set (Data X)} {A B : Set (Scalar X)} {f : Scalar X}
    (hg : GateOp U B f) (h : B ⊆ Generated U A) : f ∈ Generated U A :=
  fun P u a => a hg (fun x hx => h hx P u a)

structure Phase (q : Task X O) (S R : State X O) (A B : Set (Scalar X)) : Prop where
  input : A ⊆ S.fast ∪ S.slow
  incoming : Small A (2*q.mem)
  outgoing : Small B (2*q.mem)
  generated : B ⊆ Generated q.domain A
  stored : R.fast ∪ R.slow ⊆ (S.fast ∪ S.slow) ∪ B
  internal : R.history ⊆ S.history ∪ Generated q.domain A

theorem Run.expose (h : Run q S R t) :
    ∃ A B, A ⊆ S.slow ∧ Small A t ∧ Small B t ∧ R.slow ⊆ S.slow ∪ B ∧
      R.fast ∪ B ⊆ Generated q.domain (S.fast ∪ A) ∧
      R.history ⊆ S.history ∪ Generated q.domain (S.fast ∪ A) := by
  induction h with
  | nil =>
    exact ⟨∅,∅,empty_subset _,Small.empty _,Small.empty _,subset_union_left,
      fun _ hz => Generated.base hz,subset_union_left⟩
  | @snoc P _ s _ _ g ih =>
    obtain ⟨A,B,hA,ha,hb,hS,hG,hH⟩ := ih
    cases g with
    | drop h =>
      exact ⟨A,B,hA,ha,hb,hS,(union_subset_union_left _ h).trans hG,hH⟩
    | @gate f L hf hi hs =>
      have hg : f ∈ Generated q.domain (S.fast ∪ A) :=
        Generated.gate hf (subset_union_left.trans hG)
      refine ⟨A,B,hA,ha,hb,hS,?_,?_⟩
      · change L ∪ B ⊆ _
        grind
      · change insert f P.history ⊆ _
        grind
    | @store f _ hf _ _ =>
      refine ⟨A,insert f B,hA,ha.mono Subset.rfl (Nat.le_succ _),hb.insert _,?_,?_,hH⟩
      · change insert f P.slow ⊆ _
        grind
      · change P.fast ∪ insert f B ⊆ _
        grind
    | @read f L hf hi hs =>
      have hx := hS hf
      by_cases h : f ∈ S.slow
      · have hw := Generated.weaken (U:=q.domain)
          (show S.fast ∪ A ⊆ S.fast ∪ insert f A by grind)
        have hg : f ∈ Generated q.domain (S.fast ∪ insert f A) :=
          Generated.base (Or.inr (Or.inl rfl))
        refine ⟨insert f A,B,by grind,ha.insert _,hb.mono Subset.rfl (Nat.le_succ _),hS,?_,?_⟩
        · change L ∪ B ⊆ _
          grind
        · change P.history ⊆ _
          grind
      · refine ⟨A,B,hA,ha.mono Subset.rfl (Nat.le_succ _),hb.mono Subset.rfl (Nat.le_succ _),hS,?_,hH⟩
        change L ∪ B ⊆ _
        grind

theorem Run.phase (h : Run q S R t) (hs : Sound q S) (ht : t ≤ q.mem) :
    ∃ A B, Phase q S R A B := by
  obtain ⟨A,B,hA,ha,hb,hS,hG,hH⟩ := h.expose
  refine ⟨S.fast ∪ A,R.fast ∪ B,union_subset_union Subset.rfl hA,
    (hs.fast.union ha).mono Subset.rfl (by omega),
    (((h.sound hs).fast).union hb).mono Subset.rfl (by omega),hG,?_,hH⟩
  grind

def Count (M t p : ℕ) := 0 < p ∧ (p=1 ∨ (p-1)*M < t) ∧ t ≤ p*M

theorem Count.bound (h : Count M t p) : p*M ≤ t+M := by
  rcases h.2.1 with h1|h1
  · simp [h1]
  · have hp := h.1
    rw [Nat.sub_mul,one_mul] at h1
    omega

theorem Run.phases (h : Run q S R t) (hm : 0 < q.mem) (hs : Sound q S)
    (P : State X O → ℕ → Prop) (k : ℕ) (hk : P S k)
    (step : ∀ {Y Z n A B}, Phase q Y Z A B → P Y n → P Z (n+1)) :
    ∃ p, Count q.mem t p ∧ P R (k+p) := by
  induction t using Nat.strong_induction_on generalizing S k with
  | h t ih =>
    by_cases ht : t ≤ q.mem
    · obtain ⟨_,_,hp⟩ := h.phase hs ht
      exact ⟨1,⟨one_pos,Or.inl rfl,by simpa⟩,step hp hk⟩
    obtain ⟨Y,hY,hR⟩ := h.split (le_of_not_ge ht)
    obtain ⟨_,_,hp⟩ := hY.phase hs le_rfl
    obtain ⟨p,⟨hp₀,hp₁,hp₂⟩,hZ⟩ := ih _ (by omega) hR (hY.sound hs) (k+1) (step hp hk)
    refine ⟨p+1,⟨by omega,Or.inr ?_,?_⟩,by rwa [show k+(p+1)=k+1+p by omega]⟩
    · rw [Nat.add_sub_cancel]
      rcases hp₁ with rfl|hh
      · simpa using lt_of_not_ge ht
      · rw [Nat.sub_mul,one_mul] at hh; omega
    · rw [Nat.succ_mul]; omega

end MatrixComplexity.Communication
