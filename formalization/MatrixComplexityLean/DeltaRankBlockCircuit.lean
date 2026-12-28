import MatrixComplexityLean.DeltaRecursiveRankProduct
import MatrixComplexityLean.ArithmeticCircuitDivisionFree
import Mathlib.Data.Fintype.EquivFin

/-!
# One compiled block step of a rank-decomposition product

The two input families feed the rank-indexed copies of one inner program.
Each copy reads its own input wires. The final linear forms combine the
inner output entries, one independent form per output block entry.
-/

noncomputable section

namespace MatrixComplexity.DeltaRule.RankBlockCircuit

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler
open ArithmeticCircuitDepth
open scoped BigOperators

variable {X P S L : Type*}

private def indexedForms [Fintype S] [Fintype L] (c : Code X P)
    (read : L → S → P) (weight : L → S → ℝ) : Code X (L ⊕ P) :=
  let es := Fintype.equivFin S
  let el := Fintype.equivFin L
  (compileFormsOn c (fun j i => read (el.symm j) (es.symm i))
    (fun j i => weight (el.symm j) (es.symm i))).view (Sum.map el id)

private theorem indexedForms_spec [Fintype S] [Fintype L] (c : Code X P)
    (read : L → S → P) (weight : L → S → ℝ)
    (d : L → ℕ) (h : ∀ l s, c.portDepth (read l s) ≤ d l) :
    let f := indexedForms c read weight
    (∀ input p, f.value input (.inr p) = c.value input p) ∧
      (∀ input l, f.value input (.inl l) = ∑ s, weight l s * c.value input (read l s)) ∧
      (∀ p, f.portDepth (.inr p) = c.portDepth p) ∧
      (∀ l, f.portDepth (.inl l) ≤ d l + 1 + Nat.clog 2 (Fintype.card S)) ∧
      f.arithmeticCount ≤ c.arithmeticCount + (3 * Fintype.card S) * Fintype.card L := by
  let es := Fintype.equivFin S
  let el := Fintype.equivFin L
  let reads := fun j i => read (el.symm j) (es.symm i)
  let weights := fun j i => weight (el.symm j) (es.symm i)
  obtain ⟨he, hv, hd, hb, hc⟩ := compileFormsOn_spec c reads weights
  refine ⟨he, ?_, hd, ?_, hc⟩
  · intro input l
    change (compileFormsOn c reads weights).value input (.inl (el l)) = _
    rw [hv]
    simpa only [reads, weights, Equiv.symm_apply_apply] using
      es.symm.sum_comp (fun s => weight l s * c.value input (read l s))
  · intro l
    change (compileFormsOn c reads weights).portDepth (.inl (el l)) ≤ _
    have hm : maxReadDepth (reads (el l)) c.portDepth ≤ d l := by
      apply Finset.sup_le
      intro i _
      simpa only [reads, Equiv.symm_apply_apply] using h l (es.symm i)
    exact (hb (el l)).trans (Nat.add_le_add_right (Nat.add_le_add_right hm 1) _)

@[simp] private theorem indexedForms_divisionFree [Fintype S] [Fintype L] (c : Code X P)
    (read : L → S → P) (weight : L → S → ℝ) :
    (indexedForms c read weight).DivisionFree ↔ c.DivisionFree := by
  simp [indexedForms]

private theorem indexedForms_program_depth [Fintype S] [Fintype L] (c : Code X P)
    (read : L → S → P) (weight : L → S → ℝ) (d : ℕ) (h : ∀ l s, c.portDepth (read l s) ≤ d) :
    (indexedForms c read weight).program.depth ≤ max c.program.depth (d + 1 + Nat.clog 2 (Fintype.card S)) := by
  unfold indexedForms
  rw [Code.depth_view]
  apply compileFormsOn_program_depth
  intro j
  have hb : maxReadDepth (fun i => read ((Fintype.equivFin L).symm j) ((Fintype.equivFin S).symm i))
      c.portDepth ≤ d := Finset.sup_le (fun i _ => h _ _)
  exact Nat.add_le_add_right (Nat.add_le_add_right hb 1) _

/-- Run a copy of `inner` on each listed input tuple, exposing every
register of every copy and all of the previous ports. -/
def inlineCopies {A : Type*} {n : ℕ} (c : Code X P) (inner : Program A n) :
    (r : ℕ) → (Fin r → A → P) → Code X ((Fin r × Fin n) ⊕ P)
  | 0, _ => c.view (fun
      | .inl t => Fin.elim0 t.1
      | .inr p => p)
  | r + 1, read =>
    let previous := inlineCopies c inner r (fun t => read t.succ)
    let program := inner.renameInputs (fun a => Sum.inr (read 0 a))
    let next := previous.inlineProgram program
    next.view (fun
      | .inl (t, i) => Fin.cases (.inl i) (fun j => .inr (.inl (j, i))) t
      | .inr p => .inr (.inr p))

theorem inlineCopies_spec {A : Type*} {n : ℕ} (c : Code X P) (inner : Program A n)
    (r : ℕ) (read : Fin r → A → P) (d : ℕ)
    (h : ∀ t a, c.portDepth (read t a) ≤ d) :
    let f := inlineCopies c inner r read
    (∀ input p, f.value input (.inr p) = c.value input p) ∧
      (∀ input t i, f.value input (.inl (t, i)) =
        inner.eval (fun a => c.value input (read t a)) i) ∧
      (∀ p, f.portDepth (.inr p) = c.portDepth p) ∧
      (∀ t i, f.portDepth (.inl (t, i)) ≤ d + inner.wireDepth i) ∧
      f.arithmeticCount = c.arithmeticCount + r * inner.arithmeticCount := by
  induction r with
  | zero =>
    exact ⟨fun _ _ => rfl, fun _ t => Fin.elim0 t, fun _ => rfl, fun t => Fin.elim0 t,
      by simp [inlineCopies]⟩
  | succ r ih =>
    let previous := inlineCopies c inner r (fun t => read t.succ)
    let rename : A → (Fin r × Fin n) ⊕ P := fun a => .inr (read 0 a)
    let inner' := inner.renameInputs rename
    let next := previous.inlineProgram inner'
    obtain ⟨hev, hcv, hed, hcd, hac⟩ := ih (fun t => read t.succ) (fun t a => h t.succ a)
    have hRead : inner'.ReadsOnly fun s => previous.portDepth s ≤ d :=
      inner.renameInputs_readsOnly rename _ (fun a => (hed _).le.trans (h 0 a))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro input p
      change next.value input (.inr (.inr p)) = c.value input p
      rw [Code.inlineProgram_value_outer]
      exact hev input p
    · intro input t i
      refine Fin.cases ?_ (fun j => ?_) t
      · change next.value input (.inl i) = _
        rw [Code.inlineProgram_value_register]
        change (inner.renameInputs rename).eval (previous.value input) i = _
        rw [Program.eval_renameInputs]
        apply congrArg (fun values => inner.eval values i)
        funext a
        change previous.value input (.inr (read 0 a)) = c.value input (read 0 a)
        exact hev input (read 0 a)
      · change next.value input (.inr (.inl (j, i))) = _
        rw [Code.inlineProgram_value_outer]
        exact hcv input j i
    · intro p
      change next.portDepth (.inr (.inr p)) = c.portDepth p
      rw [Code.inlineProgram_depth_outer]
      exact hed p
    · intro t i
      refine Fin.cases ?_ (fun j => ?_) t
      · change next.portDepth (.inl i) ≤ d + inner.wireDepth i
        simpa only [inner', Program.wireDepth_renameInputs] using
          previous.inlineProgram_depth_register_of_reads inner' i d hRead
      · change next.portDepth (.inr (.inl (j, i))) ≤ d + inner.wireDepth i
        rw [Code.inlineProgram_depth_outer]
        exact hcd j i
    · change next.arithmeticCount = c.arithmeticCount + (r + 1) * inner.arithmeticCount
      rw [Code.inlineProgram_arithmeticCount, Nat.succ_mul]
      have hPrevious : previous.arithmeticCount = c.arithmeticCount + r * inner.arithmeticCount := hac
      rw [hPrevious]
      simp only [inner', Program.arithmeticCount_renameInputs, Nat.add_assoc]

theorem inlineCopies_divisionFree {A : Type*} {n : ℕ} (c : Code X P) (inner : Program A n)
    (r : ℕ) (read : Fin r → A → P) (hc : c.DivisionFree) (hi : inner.DivisionFree) :
    (inlineCopies c inner r read).DivisionFree := by
  induction r with
  | zero => exact hc
  | succ r ih =>
    simp [inlineCopies, Code.inlineProgram_divisionFree, ih, hi]

theorem inlineCopies_program_depth_le {A : Type*} {n : ℕ} (c : Code X P) (inner : Program A n)
    (r : ℕ) (read : Fin r → A → P) (d : ℕ) (h : ∀ t a, c.portDepth (read t a) ≤ d) :
    (inlineCopies c inner r read).program.depth ≤ max c.program.depth (d + inner.depth) := by
  induction r with
  | zero =>
    simp only [inlineCopies, Code.depth_view]
    exact le_max_left _ _
  | succ r ih =>
    let readTail := fun (t : Fin r) => read t.succ
    let previous := inlineCopies c inner r readTail
    let rename : A → (Fin r × Fin n) ⊕ P := fun a => .inr (read 0 a)
    have htail : ∀ t a, c.portDepth (readTail t a) ≤ d := fun t a => h t.succ a
    have hprev := ih readTail htail
    have hports := (inlineCopies_spec c inner r readTail d htail).2.2.1
    have hreads := inner.renameInputs_readsOnly rename (fun p => previous.portDepth p ≤ d)
      (fun a => (hports _).le.trans (h 0 a))
    have hnext := previous.inlineProgram_depth_le_of_reads (inner.renameInputs rename) d hreads
    rw [Program.depth_renameInputs] at hnext
    change (previous.inlineProgram (inner.renameInputs rename)).program.depth ≤ _
    exact hnext.trans (max_le hprev (le_max_right _ _))

abbrev CallInput (U V W : Type*) := (U × V) ⊕ (V × W)
abbrev OutputEntry (I K U W : Type*) := (I × K) × (U × W)

def readMatrix (c : Code X P) (input : X → ℝ) {U V : Type*} (ports : Matrix U V P) : Matrix U V ℝ :=
  fun i j => c.value input (ports i j)

section Rank

variable {I J K U V W T : Type*}
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [Fintype U] [Fintype V] [Fintype W] [Fintype T]

local notation "Coefficients" => rectangularCoefficients (I := I) (J := J) (K := K)

def inputs (D : CoefficientDecomposition Coefficients T) (c : Code X P)
    (left : (I × J) → Matrix U V P) (right : (J × K) → Matrix V W P) :
    Code X ((T × CallInput U V W) ⊕ P) :=
  let l := indexedForms c (fun p ij => left ij p.2.1 p.2.2)
    (fun (p : T × (U × V)) ij => D.left p.1 ij)
  let both := indexedForms l (fun p jk => Sum.inr (right jk p.2.1 p.2.2))
    (fun (p : T × (V × W)) jk => D.right p.1 jk)
  both.view (fun
    | .inl (t, .inl ij) => .inr (.inl (t, ij))
    | .inl (t, .inr jk) => .inl (t, jk)
    | .inr p => .inr (.inr p))

def inputWork (I J K U V W T : Type*)
    [Fintype I] [Fintype J] [Fintype K] [Fintype U] [Fintype V] [Fintype W] [Fintype T] : ℕ :=
  (3 * Fintype.card (I × J)) * Fintype.card (T × (U × V)) +
    (3 * Fintype.card (J × K)) * Fintype.card (T × (V × W))

def inputDepth (I J K : Type*) [Fintype I] [Fintype J] [Fintype K] : ℕ :=
  max (1 + Nat.clog 2 (Fintype.card (I × J))) (1 + Nat.clog 2 (Fintype.card (J × K)))

theorem inputs_spec (D : CoefficientDecomposition Coefficients T) (c : Code X P)
    (left : (I × J) → Matrix U V P) (right : (J × K) → Matrix V W P)
    (d : ℕ) (hl : ∀ ij u v, c.portDepth (left ij u v) ≤ d)
    (hr : ∀ jk v w, c.portDepth (right jk v w) ≤ d) :
    let f := inputs D c left right
    (∀ input p, f.value input (.inr p) = c.value input p) ∧
      (∀ input t u v, f.value input (.inl (t, .inl (u, v))) =
        D.leftBlocks (fun ij => readMatrix c input (left ij)) t u v) ∧
      (∀ input t v w, f.value input (.inl (t, .inr (v, w))) =
        D.rightBlocks (fun jk => readMatrix c input (right jk)) t v w) ∧
      (∀ p, f.portDepth (.inr p) = c.portDepth p) ∧
      (∀ t p, f.portDepth (.inl (t, p)) ≤ d + inputDepth I J K) ∧
      f.arithmeticCount ≤ c.arithmeticCount + inputWork I J K U V W T := by
  let lr (p : T × (U × V)) (ij : I × J) := left ij p.2.1 p.2.2
  let lw (p : T × (U × V)) (ij : I × J) := D.left p.1 ij
  let l := indexedForms c lr lw
  let rr (p : T × (V × W)) (jk : J × K) := (Sum.inr (right jk p.2.1 p.2.2) : (T × (U × V)) ⊕ P)
  let rwgt (p : T × (V × W)) (jk : J × K) := D.right p.1 jk
  let both := indexedForms l rr rwgt
  obtain ⟨lov, lnv, lod, lnd, lc⟩ := indexedForms_spec c lr lw (fun _ => d) (fun p ij => hl ij p.2.1 p.2.2)
  have hrr (p : T × (V × W)) (jk : J × K) : l.portDepth (rr p jk) ≤ d :=
    (lod _).le.trans (hr jk p.2.1 p.2.2)
  obtain ⟨rov, rnv, rod, rnd, rc⟩ := indexedForms_spec l rr rwgt (fun _ => d) hrr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro input p
    exact (rov input (.inr p)).trans (lov input p)
  · intro input t u v
    change both.value input (.inr (.inl (t, (u, v)))) = _
    rw [rov]
    simpa [lr, lw, readMatrix, CoefficientDecomposition.leftBlocks, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
      using lnv input (t, (u, v))
  · intro input t v w
    change both.value input (.inl (t, (v, w))) = _
    simpa [rr, rwgt, l, lov, readMatrix, CoefficientDecomposition.rightBlocks, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
      using rnv input (t, (v, w))
  · intro p
    exact (rod (.inr p)).trans (lod p)
  · intro t p
    cases p with
    | inl uv =>
      change both.portDepth (.inr (.inl (t, uv))) ≤ d + inputDepth I J K
      rw [rod]
      have hLeft : 1 + Nat.clog 2 (Fintype.card (I × J)) ≤ inputDepth I J K := le_max_left _ _
      exact (lnd (t, uv)).trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hLeft d)
    | inr vw =>
      change both.portDepth (.inl (t, vw)) ≤ d + inputDepth I J K
      have hRight : 1 + Nat.clog 2 (Fintype.card (J × K)) ≤ inputDepth I J K := le_max_right _ _
      exact (rnd (t, vw)).trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hRight d)
  · change both.arithmeticCount ≤ c.arithmeticCount + inputWork I J K U V W T
    exact rc.trans (by
      rw [inputWork, ← Nat.add_assoc]
      exact Nat.add_le_add_right lc _)

theorem inputs_program_depth_le (D : CoefficientDecomposition Coefficients T) (c : Code X P)
    (left : (I × J) → Matrix U V P) (right : (J × K) → Matrix V W P)
    (d : ℕ) (hl : ∀ ij u v, c.portDepth (left ij u v) ≤ d)
    (hr : ∀ jk v w, c.portDepth (right jk v w) ≤ d) :
    (inputs D c left right).program.depth ≤ max c.program.depth (d + inputDepth I J K) := by
  let lr (p : T × (U × V)) (ij : I × J) := left ij p.2.1 p.2.2
  let lw (p : T × (U × V)) (ij : I × J) := D.left p.1 ij
  let l := indexedForms c lr lw
  let rr (p : T × (V × W)) (jk : J × K) := (Sum.inr (right jk p.2.1 p.2.2) : (T × (U × V)) ⊕ P)
  let rwgt (p : T × (V × W)) (jk : J × K) := D.right p.1 jk
  have hleft (p : T × (U × V)) (ij : I × J) : c.portDepth (lr p ij) ≤ d := hl ij p.2.1 p.2.2
  have hlDepth := indexedForms_program_depth c lr lw d hleft
  have hPorts := (indexedForms_spec c lr lw (fun _ => d) hleft).2.2.1
  have hright (p : T × (V × W)) (jk : J × K) : l.portDepth (rr p jk) ≤ d :=
    (hPorts _).le.trans (hr jk p.2.1 p.2.2)
  have hrDepth := indexedForms_program_depth l rr rwgt d hright
  have hLeftOver : d + 1 + Nat.clog 2 (Fintype.card (I × J)) ≤ d + inputDepth I J K := by
    simpa [inputDepth, Nat.add_assoc] using Nat.add_le_add_left
      (le_max_left (1 + Nat.clog 2 (Fintype.card (I × J))) (1 + Nat.clog 2 (Fintype.card (J × K)))) d
  have hRightOver : d + 1 + Nat.clog 2 (Fintype.card (J × K)) ≤ d + inputDepth I J K := by
    simpa [inputDepth, Nat.add_assoc] using Nat.add_le_add_left
      (le_max_right (1 + Nat.clog 2 (Fintype.card (I × J))) (1 + Nat.clog 2 (Fintype.card (J × K)))) d
  change (indexedForms l rr rwgt).program.depth ≤ _
  exact hrDepth.trans (max_le (hlDepth.trans (max_le_max le_rfl hLeftOver))
    (hRightOver.trans (le_max_right _ _)))

def outputs (D : CoefficientDecomposition Coefficients T) (c : Code X P)
    (inner : T → Matrix U W P) : Code X (OutputEntry I K U W ⊕ P) :=
  indexedForms c (fun p t => inner t p.2.1 p.2.2)
    (fun (p : OutputEntry I K U W) t => D.output t p.1)

def outputWork (I K U W T : Type*)
    [Fintype I] [Fintype K] [Fintype U] [Fintype W] [Fintype T] : ℕ :=
  (3 * Fintype.card T) * Fintype.card (OutputEntry I K U W)

theorem outputs_spec (D : CoefficientDecomposition Coefficients T) (c : Code X P)
    (inner : T → Matrix U W P) (d : ℕ) (h : ∀ t u w, c.portDepth (inner t u w) ≤ d) :
    let f := outputs D c inner
    (∀ input p, f.value input (.inr p) = c.value input p) ∧
      (∀ input (z : I × K) u w, f.value input (.inl (z, (u, w))) =
        D.combineBlocks (fun t => readMatrix c input (inner t)) z u w) ∧
      (∀ p, f.portDepth (.inr p) = c.portDepth p) ∧
      (∀ p, f.portDepth (.inl p) ≤ d + 1 + Nat.clog 2 (Fintype.card T)) ∧
      f.arithmeticCount ≤ c.arithmeticCount + outputWork I K U W T := by
  obtain ⟨hev, hv, hed, hd, hc⟩ := indexedForms_spec c
    (fun (p : OutputEntry I K U W) t => inner t p.2.1 p.2.2)
    (fun p t => D.output t p.1) (fun _ => d) (fun p t => h t p.2.1 p.2.2)
  refine ⟨hev, ?_, hed, hd, hc⟩
  intro input z u w
  change (indexedForms c (fun (p : OutputEntry I K U W) t => inner t p.2.1 p.2.2)
    (fun p t => D.output t p.1)).value input (.inl (z, (u, w))) = _
  simpa [readMatrix, CoefficientDecomposition.combineBlocks, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    using hv input (z, (u, w))

theorem outputs_program_depth_le (D : CoefficientDecomposition Coefficients T) (c : Code X P)
    (inner : T → Matrix U W P) (d : ℕ) (h : ∀ t u w, c.portDepth (inner t u w) ≤ d) :
    (outputs D c inner).program.depth ≤ max c.program.depth (d + 1 + Nat.clog 2 (Fintype.card T)) :=
  indexedForms_program_depth c (fun (p : OutputEntry I K U W) t => inner t p.2.1 p.2.2)
    (fun p t => D.output t p.1) d (fun p t => h t p.2.1 p.2.2)

/-- All the copies read only their designated rank input, and can share
the original outer circuit without adding sequential dependencies. -/
def calls {n : ℕ} (c : Code X ((T × CallInput U V W) ⊕ P))
    (inner : Program (CallInput U V W) n) : Code X ((T × Fin n) ⊕ ((T × CallInput U V W) ⊕ P)) :=
  let e := Fintype.equivFin T
  (inlineCopies c inner (Fintype.card T) (fun q p => .inl (e.symm q, p))).view
    (Sum.map (fun q => (e q.1, q.2)) id)

theorem calls_spec {n : ℕ} (c : Code X ((T × CallInput U V W) ⊕ P))
    (inner : Program (CallInput U V W) n) (d : ℕ) (h : ∀ t p, c.portDepth (.inl (t, p)) ≤ d) :
    let f := calls c inner
    (∀ input p, f.value input (.inr p) = c.value input p) ∧
      (∀ input t i, f.value input (.inl (t, i)) = inner.eval (fun p => c.value input (.inl (t, p))) i) ∧
      (∀ p, f.portDepth (.inr p) = c.portDepth p) ∧
      (∀ t i, f.portDepth (.inl (t, i)) ≤ d + inner.wireDepth i) ∧
      f.arithmeticCount = c.arithmeticCount + Fintype.card T * inner.arithmeticCount := by
  let e := Fintype.equivFin T
  let read : Fin (Fintype.card T) → CallInput U V W → ((T × CallInput U V W) ⊕ P) :=
    fun q p => .inl (e.symm q, p)
  obtain ⟨hev, hcv, hed, hcd, hac⟩ := inlineCopies_spec c inner (Fintype.card T) read d
    (fun q p => h (e.symm q) p)
  refine ⟨hev, ?_, hed, ?_, hac⟩
  · intro input t i
    change (inlineCopies c inner (Fintype.card T) read).value input (.inl (e t, i)) = _
    simpa only [read, Equiv.symm_apply_apply] using hcv input (e t) i
  · intro t i
    exact hcd (e t) i

theorem calls_program_depth_le {n : ℕ} (c : Code X ((T × CallInput U V W) ⊕ P))
    (inner : Program (CallInput U V W) n) (d : ℕ) (h : ∀ t p, c.portDepth (.inl (t, p)) ≤ d) :
    (calls c inner).program.depth ≤ max c.program.depth (d + inner.depth) :=
  inlineCopies_program_depth_le c inner (Fintype.card T)
    (fun q p => .inl ((Fintype.equivFin T).symm q, p)) d (fun q p => h _ p)

/-- The matrix represented by the selected outputs of one circuit call. -/
def callValue {n : ℕ} (inner : Program (CallInput U V W) n) (select : U → W → Fin n)
    (left : Matrix U V ℝ) (right : Matrix V W ℝ) : Matrix U W ℝ :=
  fun u w => inner.eval (Sum.elim (fun p => left p.1 p.2) (fun p => right p.1 p.2)) (select u w)

/-- Compile the entire step, keeping all original matrix ports available. -/
def step (D : CoefficientDecomposition Coefficients T) (c : Code X P)
    (left : (I × J) → Matrix U V P) (right : (J × K) → Matrix V W P)
    {n : ℕ} (inner : Program (CallInput U V W) n) (select : U → W → Fin n) :
    Code X (OutputEntry I K U W ⊕ P) :=
  let planned := inputs D c left right
  let called := calls planned inner
  let finished := outputs D called (fun t u w => .inl (t, select u w))
  finished.view (fun
    | .inl p => .inl p
    | .inr p => .inr (.inr (.inr p)))

theorem step_spec (D : CoefficientDecomposition Coefficients T) (c : Code X P)
    (left : (I × J) → Matrix U V P) (right : (J × K) → Matrix V W P)
    {n : ℕ} (inner : Program (CallInput U V W) n) (select : U → W → Fin n)
    (d : ℕ) (hl : ∀ ij u v, c.portDepth (left ij u v) ≤ d)
    (hr : ∀ jk v w, c.portDepth (right jk v w) ≤ d) :
    let f := step D c left right inner select
    (∀ input p, f.value input (.inr p) = c.value input p) ∧
      (∀ input (z : I × K) u w, f.value input (.inl (z, (u, w))) =
        D.combineBlocks (fun t => callValue inner select
          (D.leftBlocks (fun ij => readMatrix c input (left ij)) t)
          (D.rightBlocks (fun jk => readMatrix c input (right jk)) t)) z u w) ∧
      (∀ p, f.portDepth (.inr p) = c.portDepth p) ∧
      (∀ p, f.portDepth (.inl p) ≤ d + inputDepth I J K + inner.depth + 1 + Nat.clog 2 (Fintype.card T)) ∧
      f.arithmeticCount ≤ c.arithmeticCount + inputWork I J K U V W T +
        Fintype.card T * inner.arithmeticCount + outputWork I K U W T := by
  let planned := inputs D c left right
  let called := calls planned inner
  let out (t : T) (u : U) (w : W) :=
    (Sum.inl (t, select u w) : (T × Fin n) ⊕ ((T × CallInput U V W) ⊕ P))
  obtain ⟨iev, ilv, irv, ied, idp, iac⟩ := inputs_spec D c left right d hl hr
  obtain ⟨cev, cv, ced, cdp, cac⟩ := calls_spec planned inner (d + inputDepth I J K) idp
  have hout (t : T) (u : U) (w : W) : called.portDepth (out t u w) ≤
      d + inputDepth I J K + inner.depth :=
    (cdp t (select u w)).trans (Nat.add_le_add_left (inner.wireDepth_le_depth (select u w)) _)
  obtain ⟨oev, ov, oed, odp, oac⟩ := outputs_spec D called out _ hout
  have hmatrix (input : X → ℝ) (t : T) : readMatrix called input (out t) =
      callValue inner select (D.leftBlocks (fun ij => readMatrix c input (left ij)) t)
        (D.rightBlocks (fun jk => readMatrix c input (right jk)) t) := by
    ext u w
    change called.value input (.inl (t, select u w)) = inner.eval _ (select u w)
    rw [cv]
    apply congrArg (fun value => inner.eval value (select u w))
    funext p
    cases p with
    | inl uv => exact ilv input t uv.1 uv.2
    | inr vw => exact irv input t vw.1 vw.2
  refine ⟨?_, ?_, ?_, odp, ?_⟩
  · intro input p
    exact (oev input _).trans ((cev input _).trans (iev input p))
  · intro input z u w
    change (outputs D called out).value input (.inl (z, (u, w))) = _
    simpa only [hmatrix] using ov input z u w
  · intro p
    exact (oed _).trans ((ced _).trans (ied p))
  · exact oac.trans (by rw [cac]; exact Nat.add_le_add_right (Nat.add_le_add_right iac _) _)

theorem step_program_depth_le (D : CoefficientDecomposition Coefficients T) (c : Code X P)
    (left : (I × J) → Matrix U V P) (right : (J × K) → Matrix V W P)
    {n : ℕ} (inner : Program (CallInput U V W) n) (select : U → W → Fin n)
    (d : ℕ) (hl : ∀ ij u v, c.portDepth (left ij u v) ≤ d)
    (hr : ∀ jk v w, c.portDepth (right jk v w) ≤ d) :
    (step D c left right inner select).program.depth ≤
      max c.program.depth (d + inputDepth I J K + inner.depth + 1 + Nat.clog 2 (Fintype.card T)) := by
  let planned := inputs D c left right
  let called := calls planned inner
  let out (t : T) (u : U) (w : W) :=
    (Sum.inl (t, select u w) : (T × Fin n) ⊕ ((T × CallInput U V W) ⊕ P))
  let dinputs := d + inputDepth I J K
  let dcalls := dinputs + inner.depth
  let dout := dcalls + 1 + Nat.clog 2 (Fintype.card T)
  obtain ⟨_, _, _, _, hi, _⟩ := inputs_spec D c left right d hl hr
  have hp := inputs_program_depth_le D c left right d hl hr
  have hc := calls_program_depth_le planned inner dinputs hi
  obtain ⟨_, _, _, hcd, _⟩ := calls_spec planned inner dinputs hi
  have hDepth (t : T) (u : U) (w : W) : called.portDepth (out t u w) ≤ dcalls :=
    (hcd t (select u w)).trans (Nat.add_le_add_left (inner.wireDepth_le_depth (select u w)) _)
  have ho := outputs_program_depth_le D called out dcalls hDepth
  have hInputsOut : dinputs ≤ dout := by dsimp [dcalls, dout]; omega
  have hCallsOut : dcalls ≤ dout := by dsimp [dout]; omega
  have hGlobal := hc.trans (max_le (hp.trans (max_le_max le_rfl hInputsOut))
    (hCallsOut.trans (le_max_right c.program.depth dout)))
  change (outputs D called out).program.depth ≤ max c.program.depth dout
  exact ho.trans (max_le hGlobal (le_max_right _ _))

theorem step_divisionFree (D : CoefficientDecomposition Coefficients T) (c : Code X P)
    (left : (I × J) → Matrix U V P) (right : (J × K) → Matrix V W P)
    {n : ℕ} (inner : Program (CallInput U V W) n) (select : U → W → Fin n)
    (hc : c.DivisionFree) (hi : inner.DivisionFree) :
    (step D c left right inner select).DivisionFree := by
  have hp : (inputs D c left right).DivisionFree := by simpa [inputs] using hc
  have hcalls : (calls (inputs D c left right) inner).DivisionFree := by
    simp only [calls, Code.divisionFree_view]
    exact inlineCopies_divisionFree _ inner _ _ hp hi
  simpa [step, outputs] using hcalls

private def tupleWires {A B : Type*} {k : ℕ}
    (matrix : Matrix (Fin (k + 1) → A) (Fin (k + 1) → B) P) (ab : A × B) :
    Matrix (Fin k → A) (Fin k → B) P :=
  fun i j => matrix (Fin.cons ab.1 i) (Fin.cons ab.2 j)

/-- A smaller circuit realizing the recursive rank product can be used
directly to emit the next depth, with the tuple indices of the paper. -/
theorem step_tuple_rankProduct {k n : ℕ} (D : CoefficientDecomposition Coefficients T) (c : Code X P)
    (A : Matrix (Fin (k + 1) → I) (Fin (k + 1) → J) P)
    (B : Matrix (Fin (k + 1) → J) (Fin (k + 1) → K) P)
    (inner : Program (CallInput (Fin k → I) (Fin k → J) (Fin k → K)) n)
    (select : (Fin k → I) → (Fin k → K) → Fin n)
    (hinner : ∀ L R, callValue inner select L R = rankProductAtDepth D k L R)
    (input : X → ℝ) (i : Fin (k + 1) → I) (j : Fin (k + 1) → K) :
    (step D c (tupleWires A) (tupleWires B) inner select).value input
      (.inl ((i 0, j 0), (Fin.tail i, Fin.tail j))) =
      rankProductAtDepth D (k + 1) (readMatrix c input A) (readMatrix c input B) i j := by
  obtain ⟨_, hv, _, _, _⟩ := step_spec D c (tupleWires A) (tupleWires B) inner select
    c.program.depth (fun _ _ _ => c.portDepth_le_depth _) (fun _ _ _ => c.portDepth_le_depth _)
  rw [hv]
  simp only [hinner, rankProductAtDepth, Matrix.of_apply]
  all_goals rfl

end Rank

private def rectangularWires {i j u v : ℕ}
    (A : Matrix (Fin (i * u)) (Fin (j * v)) P) (ij : Fin i × Fin j) : Matrix (Fin u) (Fin v) P :=
  fun u' v' => A (finProdFinEquiv (ij.1, u')) (finProdFinEquiv (ij.2, v'))

/-- If the supplied inner circuit multiplies its two matrices, the compiled
rank step produces every entry of the large rectangular product. -/
theorem step_rectangular_correct {l m n l' m' n' r k : ℕ}
    (D : CoefficientDecomposition
      (rectangularCoefficients (I := Fin l) (J := Fin m) (K := Fin n)) (Fin r)) (c : Code X P)
    (A : Matrix (Fin (l * l')) (Fin (m * m')) P) (B : Matrix (Fin (m * m')) (Fin (n * n')) P)
    (inner : Program (CallInput (Fin l') (Fin m') (Fin n')) k) (select : Fin l' → Fin n' → Fin k)
    (hinner : ∀ L R, callValue inner select L R = L * R) (input : X → ℝ)
    (z : Fin l × Fin n) (i : Fin l') (j : Fin n') :
    (step D c (rectangularWires A) (rectangularWires B) inner select).value input (.inl (z, (i, j))) =
      rectangularBlock (l' := l') (m' := n') (readMatrix c input A * readMatrix c input B) z i j := by
  obtain ⟨_, hv, _, _, _⟩ := step_spec D c (rectangularWires A) (rectangularWires B) inner select
    c.program.depth (fun _ _ _ => c.portDepth_le_depth _) (fun _ _ _ => c.portDepth_le_depth _)
  rw [hv]
  simp only [hinner]
  exact congrArg (fun M : Matrix (Fin l') (Fin n') ℝ => M i j)
    (rectangularBlock_mul_eq_rankProducts D (readMatrix c input A) (readMatrix c input B) z).symm

end MatrixComplexity.DeltaRule.RankBlockCircuit
