import MatrixComplexityLean.CircuitPruning
import MatrixComplexityLean.PreprocessedGateLift

/-!
# A finite family of wiring patterns with real slots

Separate real parameters from wiring data. Each pattern itself is an
ordinary source program whose extra inputs may be specialized freely.
-/

noncomputable section

namespace MatrixComplexity.CircuitTopology

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler
  PreprocessedAttention Set

variable {X C Y : Type} {n m s : ℕ}

def gateList (X : Type) (n : ℕ) : Set (Instruction X n) :=
  range Instruction.input ∪ range (fun p : Fin n × Fin n => Instruction.add p.1 p.2) ∪
  range (fun p : Fin n × Fin n => Instruction.sub p.1 p.2) ∪
  range (fun p : Fin n × Fin n => Instruction.mul p.1 p.2) ∪
  range (fun p : Fin n × Fin n => Instruction.div p.1 p.2) ∪
  range Instruction.exp ∪ range Instruction.log

theorem gateList_finite [Fintype X] (n : ℕ) : (gateList X n).Finite := by
  unfold gateList
  repeat' first | apply Set.Finite.union | apply Set.finite_range

def patterns (X : Type) : (n : ℕ) → Set (Source X n)
  | 0 => {.empty}
  | n+1 => (fun v => Source.push v.1 v.2) '' (patterns X n ×ˢ gateList X n)

theorem patterns_finite [Fintype X] (n : ℕ) : (patterns X n).Finite := by
  induction n with
  | zero => exact finite_singleton _
  | succ n ih => exact (ih.prod (gateList_finite _)).image _

theorem lift_in_patterns (P : Source X n) (slot : Fin n → C) :
    liftCacheSlots P slot ∈ patterns (X ⊕ C) n := by
  induction P with
  | empty => exact mem_singleton _
  | push p g ih =>
    refine mem_image_of_mem _ (show (liftCacheSlots p (slot ∘ Fin.succ),cacheGate (slot 0) g)
      ∈ patterns _ _ ×ˢ gateList _ _ from ⟨ih _,?_⟩)
    cases g <;> simp [gateList,cacheGate,Set.mem_range,Prod.exists]

def plugGate (c : C → ℝ) : Instruction (X ⊕ C) n → Instruction X n
  | .constant a => .constant a
  | .input (.inl i) => .input i
  | .input (.inr j) => .constant (c j)
  | .add a b => .add a b
  | .sub a b => .sub a b
  | .mul a b => .mul a b
  | .div a b => .div a b
  | .exp a => .exp a
  | .log a => .log a

def plug (c : C → ℝ) : {n : ℕ} → Source (X ⊕ C) n → Source X n
  | _, .empty => .empty
  | _, .push p g => .push (plug c p) (plugGate c g)

theorem plug_cost (P : Source (X ⊕ C) n) (c : C → ℝ) :
    (plug c P).toProgram.arithmeticCount = P.toProgram.arithmeticCount := by
  induction P with
  | empty => rfl
  | push p g ih =>
    cases g
    case input i => cases i <;> simp only [plug,plugGate,Source.toProgram,Instruction.toGate,
      Program.arithmeticCount,Gate.arithmeticCost,ih]
    all_goals simp only [plug,plugGate,Source.toProgram,Instruction.toGate,
      Program.arithmeticCount,Gate.arithmeticCost,ih]

theorem plug_ports (P : Source (X ⊕ C) n) (c : C → ℝ) :
    expLogTracePorts (plug c P) = expLogTracePorts P := by
  induction P with
  | empty => rfl
  | push p g ih =>
    cases g <;> simp only [plug,expLogTracePorts,ih]
    case input i => cases i <;> rfl
    all_goals rfl

theorem plug_eval (P : Source (X ⊕ C) n) (c : C → ℝ) (x : X → ℝ) :
    (plug c P).toProgram.eval x = P.toProgram.eval (Sum.elim x c) := by
  induction P with
  | empty => rfl
  | push p g ih =>
    funext i
    refine Fin.cases ?_ (fun j => congrFun ih j) i
    change (plugGate c g).toGate.runWith id x (· + ·) (· - ·) Unary.value Binary.value
      ((plug c p).toProgram.eval x) = g.toGate.runWith id (Sum.elim x c) (· + ·) (· - ·)
        Unary.value Binary.value (p.toProgram.eval (Sum.elim x c))
    rw [ih]
    cases g <;> try rfl
    case input i => cases i <;> rfl

theorem plug_regular (P : Source (X ⊕ C) n) (c : C → ℝ) (x : X → ℝ) :
    (plug c P).toProgram.StandardRegularAt x ↔ P.toProgram.StandardRegularAt (Sum.elim x c) := by
  induction P with
  | empty => rfl
  | push p g ih =>
    simp only [plug, Source.toProgram,Program.StandardRegularAt,ih,plug_eval]
    cases g <;> try rfl
    case input i => cases i <;> rfl

theorem plug_save (P : Source X n) (slot : Fin n → C) (c : C → ℝ)
    (hc : ∀ i, c (slot i) = savedGateConstants P i) : plug c (liftCacheSlots P slot) = P := by
  induction P with
  | empty => rfl
  | push p g ih =>
    have h : ∀ i, c ((slot ∘ Fin.succ) i) = savedGateConstants p i := fun i => hc i.succ
    simp only [liftCacheSlots,plug,ih _ h]
    cases g <;> try rfl
    case constant a =>
      have h0 : c (slot 0) = a := hc 0
      simp [cacheGate,plugGate,h0]

theorem plug_restore (P : Source X n) :
    plug (savedGateConstants P) (cacheParametrizedSource P) = P :=
  plug_save P id _ (fun _ => rfl)

abbrev Shape (X Y : Type) (s : ℕ) [Fintype Y] :=
  (i : Fin (2*s + Fintype.card Y + 1)) ×
    (patterns (X ⊕ Fin i.val) i.val) × (Y → Fin i.val)

instance [Fintype X] [Fintype Y] (s : ℕ) : Finite (Shape X Y s) := by
  letI (i : ℕ) : Finite (patterns (X ⊕ Fin i) i) := (patterns_finite _).to_subtype
  unfold Shape
  infer_instance

/-- The same finite list covers every assignment of constants. -/
theorem bounded_shape [Fintype Y] (P : Source X n) (out : Y → Fin n)
    (hs : P.toProgram.arithmeticCount ≤ s) :
    ∃ (t : Shape X Y s) (c : Fin t.1.val → ℝ),
      t.2.1.val.toProgram.arithmeticCount ≤ s ∧
      (∀ x, P.toProgram.StandardRegularAt x →
        t.2.1.val.toProgram.StandardRegularAt (Sum.elim x c)) ∧
      ∀ x y, t.2.1.val.toProgram.eval (Sum.elim x c) (t.2.2 y) = P.toProgram.eval x (out y) := by
  obtain ⟨m,Q,port,hm,hq,hr,he⟩ := prune_outputs P out
  refine ⟨⟨⟨m,by omega⟩,⟨cacheParametrizedSource Q,lift_in_patterns Q id⟩,port⟩,
    savedGateConstants Q,?_,?_,?_⟩
  · exact (liftCacheSlots_arithmeticCount Q id).le.trans (hq.trans hs)
  · intro x hx
    exact (plug_regular (cacheParametrizedSource Q) _ x).mp (by rw [plug_restore]; exact hr x hx)
  · intro x y
    exact (congrFun (cacheParametrizedSource_eval_saved Q x) (port y)).trans (he x y)

end MatrixComplexity.CircuitTopology
