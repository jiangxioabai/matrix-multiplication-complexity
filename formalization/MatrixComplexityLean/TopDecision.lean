import MatrixComplexityLean.TopModel

/-! # Certified adaptive comparison subroutines with separate resource bounds -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]

open ReverseCompiler
variable {n m s c s' c' : ℕ} {b : Bool} {D : Set (Data X)} {F : Data X → Data Y}
  {P : Program X n} {ts : List (PathTest n)}

def GoodLeaf (D : Set (Data X)) (F : Data X → Data Y) (s c : ℕ) (Q : ArithmeticPath X) :=
  Q.program.arithmeticCount ≤ s ∧ Q.tests.length ≤ c ∧ ∃ out : Y → Return Q.registers,
    ∀ x ∈ D, Q.realized x → ∀ i, returned Q x (out i) = F x i

def Leaves (b : Bool) (D : Set (Data X)) (F : Data X → Data Y)
    (P : Program X n) (ts : List (PathTest n)) (s c : ℕ) :=
  ∃ T : ArithmeticDecisionTree X n, (b = true → IsRationalDecisionTree T) ∧
    (∀ x ∈ D, P.StandardRegularAt x → T.accepts P x) ∧
    ∀ Q ∈ T.paths P ts, GoodLeaf D F (P.arithmeticCount + s) (ts.length + c) Q

def Algorithm (b : Bool) (D : Set (Data X)) (F : Data X → Data Y) (s c : ℕ) :=
  ∀ ⦃n : ℕ⦄ (P : Program X n) (ts : List (PathTest n)), Leaves b D F P ts s c

theorem Leaves.mono (h : Leaves b D F P ts s c) (hs : s ≤ s') (hc : c ≤ c') :
    Leaves b D F P ts s' c' := by
  obtain ⟨T,ht,hr,hg⟩ := h
  refine ⟨T,ht,hr,fun Q hq => ?_⟩
  obtain ⟨ha,hb,hf⟩ := hg Q hq
  exact ⟨ha.trans (Nat.add_le_add_left hs _),hb.trans (Nat.add_le_add_left hc _),hf⟩

theorem Algorithm.mono (h : Algorithm b D F s c) (hs : s ≤ s') (hc : c ≤ c') :
    Algorithm b D F s' c' := fun _ p l => (h p l).mono hs hc

theorem Algorithm.fits (h : Algorithm b D F s c) : Fits b D F (s+c) c := by
  obtain ⟨T,ht,hr,hg⟩ := h .empty []
  simp only [Program.arithmeticCount,List.length_nil,zero_add] at hg
  exact ⟨T,ht,⟨fun _ hx => hr _ hx trivial,fun _ hp => (hg _ hp).2.2⟩,
    fun _ hq _ _ _ => Nat.add_le_add (hg _ hq).1 (hg _ hq).2.1,
    fun _ hq _ _ _ => (hg _ hq).2.1⟩

theorem Leaves.finish (o : Y → Return n)
    (h : ∀ x ∈ D, ∀ i, Sum.elim id (P.eval x) (o i) = F x i) : Leaves b D F P ts s c := by
  refine ⟨.accept,by intro; trivial,fun _ _ hr => hr,?_⟩
  intro Q hq
  obtain rfl := List.mem_singleton.mp hq
  exact ⟨Nat.le_add_right ..,Nat.le_add_right ..,o,fun x hx _ => h x hx⟩

theorem Leaves.constant (a : Data Y) (h : ∀ x ∈ D, F x = a) : Leaves b D F P ts s c :=
  Leaves.finish (fun i => .inl (a i)) (fun x hx i => (congrFun (h x hx) i).symm)

def branch (D : Set (Data X)) (P : Program X n) (i j : Fin n) (k : PathSign) :=
  {x ∈ D | k.holds (P.eval x i - P.eval x j)}

theorem Leaves.compare (i j : Fin n)
    (h : ∀ k, Leaves b (branch D P i j k) F P (⟨i,j,k⟩::ts) s c) :
    Leaves b D F P ts s (c+1) := by
  choose T hrat htrue hgood using h
  refine ⟨.compare i j (T .negative) (T .zero) (T .positive),
    fun hb => ⟨⟨hrat _ hb,hrat _ hb⟩,hrat _ hb⟩,?_,?_⟩
  · intro x hx hx'
    rcases lt_trichotomy (P.eval x i - P.eval x j) 0 with hneg|hz|hpos
    · exact Or.inl ⟨hneg,htrue _ x ⟨hx,hneg⟩ hx'⟩
    · exact Or.inr (Or.inl ⟨hz,htrue _ x ⟨hx,hz⟩ hx'⟩)
    · exact Or.inr (Or.inr ⟨hpos,htrue _ x ⟨hx,hpos⟩ hx'⟩)
  · intro Q hq
    have he (k) (hk : Q ∈ (T k).paths P (⟨i,j,k⟩::ts)) :
        GoodLeaf D F (P.arithmeticCount + s) (ts.length + (c+1)) Q := by
      obtain ⟨ha,hc,out,hout⟩ := hgood k _ hk
      rw [List.length_cons] at hc
      refine ⟨ha,by omega,out,fun x hx hu => ?_⟩
      have ht := (((T k).accepts_iff_exists_path P x (⟨i,j,k⟩::ts)).mpr ⟨Q,hk,hu⟩).2
      exact hout x ⟨hx,ht _ List.mem_cons_self⟩ hu
    simp only [ArithmeticDecisionTree.paths,List.mem_append] at hq
    rcases hq with (h|h)|h
    · exact he .negative h
    · exact he .zero h
    · exact he .positive h

theorem Leaves.step (g : Gate X n) (hgate : b = true → IsRationalGate g)
    (hr : ∀ x ∈ D, P.StandardRegularAt x → (P.push g).StandardRegularAt x)
    (h : Leaves b D F (P.push g) (ts.map PathTest.shift) s c) :
    Leaves b D F P ts (g.arithmeticCost+s) c := by
  obtain ⟨T,ht,ha,hb⟩ := h
  refine ⟨.step g T,fun he => ⟨hgate he,ht he⟩,fun x hx hpx => ha _ hx (hr _ hx hpx),?_⟩
  simpa only [ArithmeticDecisionTree.paths,Program.arithmeticCount,List.length_map,add_assoc] using hb

def transportGate (f : Fin n → Fin m) : Gate X n → Gate X m
  | .input x => .input x
  | .constant x => .constant x
  | .add i j => .add (f i) (f j)
  | .sub i j => .sub (f i) (f j)
  | .binary op i j => .binary op (f i) (f j)
  | .unary op i => .unary op (f i)

theorem prepend_program (Q : Program X m) (hQ : b = true → IsRationalProgram Q)
    (hq : ∀ x ∈ D, Q.StandardRegularAt x)
    (h : ∀ {k} (U : Program X k) (l : List (PathTest k)) (f : Fin m → Fin k),
      (∀ x ∈ D, ∀ i, U.eval x (f i) = Q.eval x i) → Leaves b D F U l s c) :
    Leaves b D F P ts (Q.arithmeticCount+s) c := by
  induction Q generalizing s with
  | empty =>
    simpa [Program.arithmeticCount] using h P ts Fin.elim0 (fun _ _ i => Fin.elim0 i)
  | push Q g ih =>
    rw [Program.arithmeticCount,add_assoc]
    refine ih (fun h => (hQ h).1) (fun _ hx => (hq _ hx).1) ?_
    intro k U l f hf
    let G := transportGate f g
    have hG : G.arithmeticCost = g.arithmeticCost := by cases g <;> rfl
    rw [← hG]
    apply Leaves.step G
    · intro hb
      have hg := (hQ hb).2
      cases g <;> exact hg
    · intro x hx hu
      refine ⟨hu,?_⟩
      have hg := (hq x hx).2
      cases g <;> simp only [G,transportGate,hf x hx] <;> exact hg
    · apply h _ _ (Fin.cases 0 (fun i => (f i).succ))
      intro x hx i
      refine Fin.cases ?_ (fun j => ?_) i
      · have he (j) := hf x hx j
        simp only [Program.eval] at he
        cases g <;> simp [Program.eval,Program.runWith,G,transportGate,Gate.runWith,he]
      · simpa [Program.eval,Program.runWith] using hf x hx j

end MatrixComplexity.BatchedTop1
