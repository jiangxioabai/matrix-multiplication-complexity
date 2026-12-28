import MatrixComplexityLean.CacheAlgebraicLifting

/-!
# Freeing the partials of operation nodes

Each operand of a nonlinear gate has its own slot. The constant
partials of addition and subtraction can stay fixed throughout.
-/
noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates
open MatrixProductVerification AnalyticRank Tame

variable {X I J O : Type} {n : ℕ}

abbrev Slots (n : ℕ) := Fin n × Bool

def tailSlots (z : Vec (Slots (n+1))) : Vec (Slots n) := fun i => z (i.1.succ,i.2)

def fwdGate (r : X → Vec J) (z : Vec (Slots (n+1))) (v : Fin n → Vec J)
    (g : Gate X n) : Vec J :=
  g.runWith (fun _ => 0) r (· + ·) (· - ·) (fun _ a => z (0,false) • a)
    (fun _ a b => z (0,false) • a + z (0,true) • b) v

def forward (r : X → Vec J) : {n : ℕ} → Program X n → Vec (Slots n) → Fin n → Vec J
  | _, .empty, _ => Fin.elim0
  | _, .push prev g, z =>
    let v := forward r prev (tailSlots z)
    Fin.cons (fwdGate r z v g) v

theorem forward_is_polynomial (r : X → Vec J) (P : Program X n)
    (z : Vec I → Vec (Slots n)) (hz : ∀ a, PolyExpr fun u => z u a)
    (i : Fin n) (j : J) : PolyExpr (fun u => forward r P (z u) i j) := by
  induction P with
  | empty => exact Fin.elim0 i
  | push prev gate ih =>
    have h := ih (fun u => tailSlots (z u)) (fun a => hz (a.1.succ,a.2))
    refine Fin.cases ?_ h i
    cases gate with
    | constant c => exact PolyExpr.const 0
    | input x => exact PolyExpr.const (r x j)
    | add a b => exact (h a).add (h b)
    | sub a b => exact (h a).sub (h b)
    | unary _ a => exact (hz (0,false)).mul (h a)
    | binary _ a b => exact ((hz (0,false)).mul (h a)).add ((hz (0,true)).mul (h b))

theorem forward_specializes (r : X → Vec J) (P : Program X n) (x : Vec X) :
    ∃ z, ∀ i, forward r P z i = (P.evalJet x (0 : X → Unit → ℝ) r i).right := by
  induction P with
  | empty => exact ⟨0, fun i => Fin.elim0 i⟩
  | @push k prev gate ih =>
    obtain ⟨u,hu⟩ := ih
    let v := prev.evalJet x (0 : X → Unit → ℝ) r
    let z (a b : ℝ) : Vec (Slots (k+1)) := fun p =>
      Fin.cases (if p.2 then b else a) (fun i => u (i,p.2)) p.1
    have step (g : Gate X k) (a b : ℝ)
        (h : fwdGate r (z a b) (fun i => (v i).right) g =
          ((prev.push g).evalJet x (0 : X → Unit → ℝ) r 0).right) :
        ∃ w, ∀ i, forward r (prev.push g) w i =
          ((prev.push g).evalJet x (0 : X → Unit → ℝ) r i).right := by
      refine ⟨z a b,fun i => Fin.cases ?_ (fun j => hu j) i⟩
      change fwdGate r (z a b) (forward r prev u) g = _
      rw [funext hu]
      exact h
    cases gate with
    | constant c => exact step (.constant c) 0 0 rfl
    | input p => exact step (.input p) 0 0 rfl
    | add a b => exact step (.add a b) 0 0 rfl
    | sub a b => exact step (.sub a b) 0 0 rfl
    | unary op a => exact step (.unary op a) (op.first (v a).value) 0 rfl
    | binary op a b =>
      exact step (.binary op a b) (op.dx (v a).value (v b).value)
        (op.dy (v a).value (v b).value) rfl

end MatrixComplexity.TransformerCacheUpdates
