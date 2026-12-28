import MatrixComplexityLean.CircuitFiniteOperations
import MatrixComplexityLean.PreprocessedGateLift

/-!
# Counting arithmetic and transcendental work simultaneously

On regular programs every unary gate is an exponential or logarithm.
The same program witnesses both bounds, including after inlining.
-/

noncomputable section

namespace MatrixComplexity.CircuitWork

open Set MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler
  PreprocessedAttention ArithmeticInputCode

variable {I J K L : Type} {n s t a b : ℕ}

def unaryCharge : Gate I n → ℕ
  | .unary _ _ => 1
  | _ => 0

def transCount : {n : ℕ} → Program I n → ℕ
  | _, .empty => 0
  | _, .push prev g => transCount prev + unaryCharge g

theorem transCount_source (P : Source I n) :
    transCount P.toProgram = (expLogTracePorts P).length := by
  induction P with
  | empty => rfl
  | push p g ih =>
    cases g <;> simp [Source.toProgram,transCount,ih,Instruction.toGate,unaryCharge,
      expLogTracePorts,gateTracePorts,add_comm]

theorem transCount_arithmetic (P : Program I n) :
    transCount P ≤ P.arithmeticCount := by
  induction P with
  | empty => exact le_rfl
  | push p g ih =>
    cases g <;> simp only [transCount,unaryCharge,Program.arithmeticCount,Gate.arithmeticCost] <;> omega

theorem transCount_df (P : Program I n) (h : P.DivisionFree) : transCount P = 0 := by
  induction P with
  | empty => rfl
  | push p g ih =>
    rw [transCount,ih h.1,zero_add]
    cases g <;> try rfl
    exact False.elim h.2

theorem transCount_inline (c : Code I J) (P : Program J n) :
    transCount (c.inlineProgram P).program = transCount c.program + transCount P := by
  induction P with
  | empty => rfl
  | push p g ih =>
    rw [transCount,← add_assoc,← ih]
    cases g <;> rfl

def Budget (U : Set (Data I)) (f : Data I → Data J) (s a : ℕ) : Prop :=
  ∃ c : Code I J, c.arithmeticCount ≤ s ∧ transCount c.program ≤ a ∧
    ∀ x ∈ U, c.RegularAt x ∧ c.value x = f x

def TC (U : Set (Data I)) (f : Data I → Data J) (a : ℕ) : Prop := ∃ s, Budget U f s a

variable {U W : Set (Data I)} {V : Set (Data J)}
  {f g : Data I → Data J} {h : Data J → Data K} {k : Data I → Data K}

theorem Budget.eac (hf : Budget U f s a) : EAC U f s := by
  obtain ⟨c,hc,_,he⟩ := hf
  exact ⟨c,hc,by simp,he⟩

theorem Budget.of_df (hf : DF f s) (U : Set (Data I)) : Budget U f s 0 := by
  obtain ⟨c,hc,hd,he⟩ := hf
  exact ⟨c,hc,(transCount_df _ (hd rfl)).le,fun x _ => he x trivial⟩

theorem Budget.mono (hf : Budget U f s a) (hs : s ≤ t) (ha : a ≤ b) : Budget U f t b := by
  obtain ⟨c,hc,hd,he⟩ := hf
  exact ⟨c,hc.trans hs,hd.trans ha,he⟩

theorem Budget.congrOn (hf : Budget U f s a) (h : ∀ x ∈ U, ∀ j, f x j = g x j) :
    Budget U g s a := by
  obtain ⟨c,hc,hd,he⟩ := hf
  exact ⟨c,hc,hd,fun x hx => ⟨(he x hx).1,(he x hx).2.trans (funext (h x hx))⟩⟩

theorem Budget.congr (hf : Budget U f s a) (h : ∀ x j, f x j = g x j) :
    Budget U g s a := hf.congrOn (fun x _ => h x)

theorem Budget.restrict (hf : Budget U f s a) (hw : W ⊆ U) : Budget W f s a := by
  obtain ⟨c,hc,hd,he⟩ := hf
  exact ⟨c,hc,hd,fun x hx => he x (hw hx)⟩

theorem Budget.view (hf : Budget U f s a) (ρ : K → J) :
    Budget U (fun x i => f x (ρ i)) s a := by
  obtain ⟨c,hc,hd,he⟩ := hf
  exact ⟨c.view ρ,hc,hd,fun x hx => ⟨(he x hx).1,funext fun i => congrFun (he x hx).2 (ρ i)⟩⟩

theorem Budget.read [Fintype I] (U : Set (Data I)) (ρ : J → I) :
    Budget U (fun x j => x (ρ j)) 0 0 := Budget.of_df (CircuitWork.read true univ ρ) U

theorem Budget.seqKeep (hf : Budget U f s a) (hh : Budget V h t b) (hm : MapsTo f U V) :
    Budget U (fun x => Sum.elim (f x) (h (f x))) (s+t) (a+b) := by
  obtain ⟨c,hc,hd,he⟩ := hf
  obtain ⟨d,hd',ht,hv⟩ := hh
  refine ⟨(c.inlineProgram d.program).view (Sum.elim Sum.inr (Sum.inl ∘ d.port)),?_,?_,?_⟩
  · rw [Code.arithmeticCount_view,Code.inlineProgram_arithmeticCount]
    exact Nat.add_le_add hc hd'
  · exact (transCount_inline c d.program).le.trans (Nat.add_le_add hd ht)
  · intro x hx
    obtain ⟨hcr,hcv⟩ := he x hx
    obtain ⟨hdr,hdv⟩ := hv _ (hm hx)
    constructor
    · rw [Code.regularAt_view,Code.inlineProgram_regularAt,hcv]
      exact ⟨hcr,hdr⟩
    · funext i
      cases i with
      | inl i => simp [hcv]
      | inr i =>
        rw [Code.value_view,Sum.elim_inr,Function.comp_apply,Code.inlineProgram_value_register,hcv]
        exact congrFun hdv i

theorem Budget.compOn (hf : Budget U f s a) (hh : Budget V h t b) (hm : MapsTo f U V) :
    Budget U (fun x => h (f x)) (s+t) (a+b) := (hf.seqKeep hh hm).view Sum.inr

theorem Budget.thenDo (hf : Budget U f s a) (hh : Budget univ h t b) :
    Budget U (fun x => h (f x)) (s+t) (a+b) := hf.compOn hh (fun _ _ => trivial)

theorem Budget.thenDF (hf : Budget U f s a) (hh : DF h t) :
    Budget U (fun x => h (f x)) (s+t) a := hf.thenDo (Budget.of_df hh _)

theorem Budget.keepInputs [Fintype I] (hf : Budget U f s a) :
    Budget U (fun x => Sum.elim x (f x)) s a := by
  have h' := (Budget.read U (id : I → I)).seqKeep hf (fun _ hx => hx)
  rw [zero_add,zero_add] at h'
  exact h'

theorem Budget.pair [Fintype I] [Fintype J] (hf : Budget U f s a) (hk : Budget U k t b) :
    Budget U (fun x => Sum.elim (f x) (k x)) (s+t) (a+b) := by
  let V' : Set (Data (I ⊕ J)) := {x | (fun i => x (.inl i)) ∈ U}
  have hb := (Budget.read V' (Sum.inl : I → I ⊕ J)).compOn hk (fun _ hx => hx)
  have hz := (hf.keepInputs.seqKeep hb (fun _ hx => hx)).view
    (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr : J ⊕ K → (I ⊕ J) ⊕ K)
  rw [zero_add,zero_add] at hz
  exact hz.congr (by intro x i; cases i <;> rfl)

theorem Budget.parallel [Fintype I] [Fintype J] (F : Fin n → Data I → Data J)
    (hF : ∀ i, Budget U (F i) s a) :
    Budget U (fun x (p : Fin n × J) => F p.1 x p.2) (n*s) (n*a) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_mul]
    exact (Budget.read U (fun p : Fin 0 × J => Fin.elim0 p.1)).congr (fun _ p => Fin.elim0 p.1)
  | succ n ih =>
    have ht := ih (fun i => F i.succ) (fun i => hF i.succ)
    rw [Nat.succ_mul,Nat.succ_mul,Nat.add_comm (n*s) s,Nat.add_comm (n*a) a]
    apply (((hF 0).pair ht).view (fun p : Fin (n+1) × J =>
      Fin.cases (Sum.inl p.2) (fun i => Sum.inr (i,p.2)) p.1)).congr
    rintro x ⟨i,j⟩
    refine Fin.cases ?_ (fun k => ?_) i <;> rfl

theorem Budget.family [Fintype I] [Fintype J] (f : Data I → Data J)
    (hh : ∀ j, Budget U (fun x (_ : Unit) => f x j) s a) :
    Budget U f (Fintype.card J*s) (Fintype.card J*a) := by
  let e := Fintype.equivFin J
  have h' := Budget.parallel (fun i x (_ : Unit) => f x (e.symm i)) (fun i => hh _)
  apply (h'.view (fun j => (e j,()))).congr
  simp

theorem Budget.exps [Fintype I] [Fintype J] (U : Set (Data I)) (p : J → I) :
    Budget U (fun x j => Real.exp (x (p j))) (Fintype.card J) (Fintype.card J) := by
  rw [← mul_one (Fintype.card J)]
  apply Budget.family
  intro j
  let c := inputCode I
  let d := c.append (.unary Unary.exp (c.port (p j)))
  refine ⟨d.view (fun _ => none),?_,?_,?_⟩
  · simp [d,c,Gate.arithmeticCost]
  · change transCount c.program + 1 ≤ 1
    rw [transCount_df c.program inputCode_divisionFree]
  · intro x _
    constructor
    · exact ⟨c.program.standardRegularAt_of_divisionFree inputCode_divisionFree x,Or.inl rfl⟩
    · funext i
      change d.value x none = _
      rw [Code.value_append_new]
      change Real.exp (c.value x (p j)) = _
      rw [inputCode_value]

theorem Budget.divide [Fintype I] [Fintype J] (p q : J → I)
    (hn : ∀ x ∈ U, ∀ j, x (q j) ≠ 0) :
    Budget U (fun x j => x (p j) / x (q j)) (Fintype.card J) 0 := by
  rw [← Nat.mul_one (Fintype.card J),← Nat.mul_zero (Fintype.card J)]
  apply Budget.family
  intro j
  let c := inputCode I
  let d := c.divWire (p j) (q j)
  refine ⟨d.view (fun _ => none),?_,?_,?_⟩
  · simp [d,c,Code.divWire,Gate.arithmeticCost]
  · exact (transCount_df c.program inputCode_divisionFree).le
  · intro x hx
    constructor
    · exact (Code.regularAt_divWire c _ _ _).mpr
        ⟨c.program.standardRegularAt_of_divisionFree inputCode_divisionFree x,
          by simpa only [c,inputCode_value] using hn x hx j⟩
    · funext i
      simp [d,c]

end MatrixComplexity.CircuitWork
