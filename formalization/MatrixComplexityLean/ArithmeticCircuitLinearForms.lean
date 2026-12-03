import MatrixComplexityLean.ArithmeticCircuitDepth

/-!
# Linear forms on existing arithmetic wires

Each weighted term uses one scalar multiplication. A balanced sum combines
the terms. When several forms are emitted, they all read the original ports,
so their dependency depths are independent of their order of emission.
-/

noncomputable section

namespace MatrixComplexity.ArithmeticCircuitDepth

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler
open scoped BigOperators

universe u v w

variable {X : Type u} {R : Type v} {A : Type w}

/-- Maximum depth of the wires referenced by the input list. -/
def maxReadDepth {n : ℕ} (read : Fin n → R) (depth : R → ℕ) : ℕ :=
  Finset.univ.sup fun i => depth (read i)

theorem depth_le_maxReadDepth {n : ℕ} (read : Fin n → R) (depth : R → ℕ) (i : Fin n) :
    depth (read i) ≤ maxReadDepth read depth := by
  exact Finset.le_sup (f := fun j => depth (read j)) (Finset.mem_univ i)

/-! A block can be emitted in any code that still exposes its original
inputs. Both products and complete forms use the same family construction. -/

private structure Block (X : Type u) (R : Type v) (A : Type w) where
  emit {S : Type v} : Code X S → (R → S) → A → Code X (Option S)
  evaluate : A → (R → ℝ) → ℝ
  depthBound : A → (R → ℕ) → ℕ
  arithmeticBound : ℕ
  oldValue {S : Type v} (c : Code X S) (ports : R → S) (a : A) (input : X → ℝ) (s : S) :
    (emit c ports a).value input (some s) = c.value input s
  newValue {S : Type v} (c : Code X S) (ports : R → S) (a : A) (input : X → ℝ) :
    (emit c ports a).value input none = evaluate a (fun r => c.value input (ports r))
  oldDepth {S : Type v} (c : Code X S) (ports : R → S) (a : A) (s : S) :
    (emit c ports a).portDepth (some s) = c.portDepth s
  newDepth {S : Type v} (c : Code X S) (ports : R → S) (a : A) :
    (emit c ports a).portDepth none ≤ depthBound a (fun r => c.portDepth (ports r))
  programDepth {S : Type v} (c : Code X S) (ports : R → S) (a : A) :
    (emit c ports a).program.depth ≤ max c.program.depth (depthBound a (fun r => c.portDepth (ports r)))
  arithmeticCost {S : Type v} (c : Code X S) (ports : R → S) (a : A) :
    (emit c ports a).arithmeticCount ≤ c.arithmeticCount + arithmeticBound

private def Block.family (block : Block X R A) (c : Code X R) :
    (n : ℕ) → (Fin n → A) → Code X (Fin n ⊕ R)
  | 0, _ => c.view (fun
      | .inl i => Fin.elim0 i
      | .inr r => r)
  | n + 1, data =>
    let previous := block.family c n (fun i => data i.succ)
    let next := block.emit previous Sum.inr (data 0)
    next.view (fun
      | .inl i => Fin.cases none (fun j => some (.inl j)) i
      | .inr r => some (.inr r))

private theorem Block.family_spec (block : Block X R A) (c : Code X R) (n : ℕ)
    (data : Fin n → A) :
    let compiled := block.family c n data
    (∀ input r, compiled.value input (.inr r) = c.value input r) ∧
      (∀ input i, compiled.value input (.inl i) = block.evaluate (data i) (c.value input)) ∧
      (∀ r, compiled.portDepth (.inr r) = c.portDepth r) ∧
      (∀ i, compiled.portDepth (.inl i) ≤ block.depthBound (data i) c.portDepth) ∧
      compiled.arithmeticCount ≤ c.arithmeticCount + block.arithmeticBound * n := by
  induction n with
  | zero =>
    exact ⟨fun _ _ => rfl, fun _ i => Fin.elim0 i, fun _ => rfl, fun i => Fin.elim0 i,
      by simp [Block.family]⟩
  | succ n ih =>
    let previous := block.family c n (fun i => data i.succ)
    let next := block.emit previous Sum.inr (data 0)
    obtain ⟨hOldValue, hNewValue, hOldDepth, hNewDepth, hCost⟩ := ih (fun i => data i.succ)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro input r
      change next.value input (some (.inr r)) = c.value input r
      exact (block.oldValue previous Sum.inr (data 0) input (.inr r)).trans (hOldValue input r)
    · intro input i
      refine Fin.cases ?_ (fun j => ?_) i
      · change next.value input none = block.evaluate (data 0) (c.value input)
        have hp : (fun r => previous.value input (.inr r)) = c.value input :=
          funext (hOldValue input)
        have hv := block.newValue previous Sum.inr (data 0) input
        rw [hp] at hv
        exact hv
      · change next.value input (some (.inl j)) = block.evaluate (data j.succ) (c.value input)
        exact (block.oldValue previous Sum.inr (data 0) input (.inl j)).trans (hNewValue input j)
    · intro r
      change next.portDepth (some (.inr r)) = c.portDepth r
      exact (block.oldDepth previous Sum.inr (data 0) (.inr r)).trans (hOldDepth r)
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change next.portDepth none ≤ block.depthBound (data 0) c.portDepth
        have hp : (fun r => previous.portDepth (.inr r)) = c.portDepth := funext hOldDepth
        have hd := block.newDepth previous Sum.inr (data 0)
        rw [hp] at hd
        exact hd
      · change next.portDepth (some (.inl j)) ≤ block.depthBound (data j.succ) c.portDepth
        rw [block.oldDepth]
        exact hNewDepth j
    · change next.arithmeticCount ≤ c.arithmeticCount + block.arithmeticBound * (n + 1)
      rw [Nat.mul_succ]
      simpa only [Nat.add_assoc] using (block.arithmeticCost previous Sum.inr (data 0)).trans
        (Nat.add_le_add_right hCost block.arithmeticBound)

private theorem Block.family_programDepth (block : Block X R A) (c : Code X R) (n : ℕ)
    (data : Fin n → A) (d : ℕ) (h : ∀ i, block.depthBound (data i) c.portDepth ≤ d) :
    (block.family c n data).program.depth ≤ max c.program.depth d := by
  induction n with
  | zero =>
    simp only [Block.family, Code.depth_view]
    exact le_max_left _ _
  | succ n ih =>
    let previous := block.family c n (fun i => data i.succ)
    let next := block.emit previous Sum.inr (data 0)
    have hprev : previous.program.depth ≤ max c.program.depth d :=
      ih (fun i => data i.succ) (fun i => h i.succ)
    have hports : (fun r => previous.portDepth (.inr r)) = c.portDepth :=
      funext (block.family_spec c n (fun i => data i.succ)).2.2.1
    have hnext := block.programDepth previous Sum.inr (data 0)
    change next.program.depth ≤ max c.program.depth d
    rw [hports] at hnext
    exact hnext.trans (max_le hprev ((h 0).trans (le_max_right _ _)))

private def weightedProduct {S : Type v} (c : Code X S) (r : S) (a : ℝ) : Code X (Option S) :=
  ((c.constantWire a).mulWire none (some r)).view (fun
    | none => none
    | some s => some (some s))

@[simp] private theorem portDepth_constantWire_old {S : Type v} (c : Code X S) (a : ℝ) (s : S) :
    (c.constantWire a).portDepth (some s) = c.portDepth s :=
  c.portDepth_append_old (.constant a) s

@[simp] private theorem portDepth_mulWire_old {S : Type v} (c : Code X S) (a b s : S) :
    (c.mulWire a b).portDepth (some s) = c.portDepth s :=
  c.portDepth_append_old (.binary Binary.mul (c.port a) (c.port b)) s

@[simp] private theorem arithmeticCount_constantWire {S : Type v} (c : Code X S) (a : ℝ) :
    (c.constantWire a).arithmeticCount = c.arithmeticCount := by
  simp [Code.constantWire, Gate.arithmeticCost]

@[simp] private theorem arithmeticCount_mulWire {S : Type v} (c : Code X S) (a b : S) :
    (c.mulWire a b).arithmeticCount = c.arithmeticCount + 1 :=
  c.arithmeticCount_append (.binary Binary.mul (c.port a) (c.port b))

@[simp] private theorem depth_constantWire {S : Type v} (c : Code X S) (a : ℝ) :
    (c.constantWire a).program.depth = c.program.depth := by
  simp [Code.constantWire, Gate.wireDepth, Gate.runWith]

@[simp] private theorem depth_mulWire {S : Type v} (c : Code X S) (a b : S) :
    (c.mulWire a b).program.depth = max c.program.depth (max (c.portDepth a) (c.portDepth b) + 1) :=
  c.depth_append (.binary Binary.mul (c.port a) (c.port b))

private def productBlock : Block X R (ℝ × R) where
  emit c ports data := weightedProduct c (ports data.2) data.1
  evaluate data val := data.1 * val data.2
  depthBound data depth := depth data.2 + 1
  arithmeticBound := 1
  oldValue _ _ _ _ _ := by simp [weightedProduct]
  newValue _ _ _ _ := by simp [weightedProduct]
  oldDepth _ _ _ _ := by simp [weightedProduct]
  newDepth _ _ _ := by simp [weightedProduct]
  programDepth _ _ _ := by simp [weightedProduct]
  arithmeticCost _ _ _ := by simp [weightedProduct]

/-- Emit `∑ i, weight i * read i`. The output is `none`, and every original
port is accessible as `some r`. -/
def compileForm {n : ℕ} (c : Code X R) (read : Fin n → R) (weight : Fin n → ℝ) :
    Code X (Option R) :=
  let products := productBlock.family c n (fun i => (weight i, read i))
  let withZero := products.constantWire 0
  let sum := SumTree.compileFin withZero (fun i => some (.inl i)) none
  sum.view (fun
    | none => none
    | some r => some (some (.inr r)))

/-- Semantics, arithmetic count, and dependency depth of one linear form. -/
theorem compileForm_spec {n : ℕ} (c : Code X R) (read : Fin n → R) (weight : Fin n → ℝ) :
    let f := compileForm c read weight
    (∀ input r, f.value input (some r) = c.value input r) ∧
      (∀ input, f.value input none = ∑ i, weight i * c.value input (read i)) ∧
      (∀ r, f.portDepth (some r) = c.portDepth r) ∧
      f.portDepth none ≤ maxReadDepth read c.portDepth + 1 + Nat.clog 2 n ∧
      f.arithmeticCount ≤ c.arithmeticCount + 3 * n := by
  let block : Block X R (ℝ × R) := productBlock
  let products := block.family c n (fun i => (weight i, read i))
  let withZero := products.constantWire 0
  let ports : Fin n → Option (Fin n ⊕ R) := fun i => some (.inl i)
  let sum := SumTree.compileFin withZero ports none
  let d := maxReadDepth read c.portDepth + 1
  obtain ⟨hOldValue, hNewValue, hOldDepth, hNewDepth, hProducts⟩ :=
    block.family_spec c n (fun i => (weight i, read i))
  have hwires (i : Fin n) : withZero.portDepth (ports i) ≤ d := by
    change (products.constantWire 0).portDepth (some (.inl i)) ≤ d
    rw [portDepth_constantWire_old]
    exact (hNewDepth i).trans (Nat.add_le_add_right (depth_le_maxReadDepth read c.portDepth i) 1)
  have hzero : withZero.portDepth none ≤ d := by
    simp [withZero]
  obtain ⟨hSumValue, hSumCost, hSumDepth⟩ := SumTree.compileFin_bounds withZero ports none d hwires hzero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro input r
    change sum.value input (some (some (.inr r))) = c.value input r
    simp [sum, withZero, SumTree.compileFin]
    exact hOldValue input r
  · intro input
    change sum.value input none = ∑ i, weight i * c.value input (read i)
    have hz : withZero.value input none = 0 := by simp [withZero]
    rw [hSumValue input hz]
    apply Finset.sum_congr rfl
    intro i _
    change (products.constantWire 0).value input (some (.inl i)) = weight i * c.value input (read i)
    rw [Code.value_constantWire_old]
    exact hNewValue input i
  · intro r
    change sum.portDepth (some (some (.inr r))) = c.portDepth r
    simp [sum, withZero, SumTree.compileFin]
    exact hOldDepth r
  · exact hSumDepth
  · change sum.arithmeticCount ≤ c.arithmeticCount + 3 * n
    have hcost : sum.arithmeticCount ≤ products.arithmeticCount + 2 * n := by
      simpa only [withZero, arithmeticCount_constantWire] using hSumCost
    have hprod : products.arithmeticCount ≤ c.arithmeticCount + n := by
      change products.arithmeticCount ≤ c.arithmeticCount + 1 * n at hProducts
      simpa only [Nat.one_mul] using hProducts
    omega

theorem compileForm_program_depth {n : ℕ} (c : Code X R) (read : Fin n → R) (weight : Fin n → ℝ) :
    (compileForm c read weight).program.depth ≤
      max c.program.depth (maxReadDepth read c.portDepth + 1 + Nat.clog 2 n) := by
  let block : Block X R (ℝ × R) := productBlock
  let products := block.family c n (fun i => (weight i, read i))
  let withZero := products.constantWire 0
  let ports : Fin n → Option (Fin n ⊕ R) := fun i => some (.inl i)
  let sum := SumTree.compileFin withZero ports none
  let d := maxReadDepth read c.portDepth + 1
  have hterms (i : Fin n) : block.depthBound (weight i, read i) c.portDepth ≤ d :=
    Nat.add_le_add_right (depth_le_maxReadDepth read c.portDepth i) 1
  have hprod : products.program.depth ≤ max c.program.depth d :=
    block.family_programDepth c n (fun i => (weight i, read i)) d hterms
  have hNewDepth := (block.family_spec c n (fun i => (weight i, read i))).2.2.2.1
  have hwires (i : Fin n) : withZero.portDepth (ports i) ≤ d := by
    change (products.constantWire 0).portDepth (some (.inl i)) ≤ d
    rw [portDepth_constantWire_old]
    exact (hNewDepth i).trans (hterms i)
  have hzero : withZero.portDepth none ≤ d := by simp [withZero]
  have hsum := (SumTree.compileFin_bounds withZero ports none d hwires hzero).2.2
  have hall : sum.program.depth = max withZero.program.depth (sum.portDepth none) := by
    unfold sum SumTree.compileFin
    exact SumTree.compile_program_depth _ _ _
  change sum.program.depth ≤ max c.program.depth (d + Nat.clog 2 n)
  rw [hall]
  apply max_le
  · simpa only [withZero, depth_constantWire] using hprod.trans (max_le_max le_rfl (Nat.le_add_right _ _))
  · exact hsum.trans (le_max_right _ _)

private def linearFormBlock {n : ℕ} (read : Fin n → R) : Block X R (Fin n → ℝ) where
  emit c ports weight := compileForm c (ports ∘ read) weight
  evaluate weight val := ∑ i, weight i * val (read i)
  depthBound _ depth := maxReadDepth read depth + 1 + Nat.clog 2 n
  arithmeticBound := 3 * n
  oldValue c ports weight input s := (compileForm_spec c (ports ∘ read) weight).1 input s
  newValue c ports weight input := (compileForm_spec c (ports ∘ read) weight).2.1 input
  oldDepth c ports weight s := (compileForm_spec c (ports ∘ read) weight).2.2.1 s
  newDepth c ports weight := (compileForm_spec c (ports ∘ read) weight).2.2.2.1
  programDepth c ports weight := compileForm_program_depth c (ports ∘ read) weight
  arithmeticCost c ports weight := (compileForm_spec c (ports ∘ read) weight).2.2.2.2

/-- Emit a family of forms reading the same original wires. The forms are
available at `Sum.inl`, and original wires are available at `Sum.inr`. -/
def compileForms {n k : ℕ} (c : Code X R) (read : Fin n → R) (weights : Fin k → Fin n → ℝ) :
    Code X (Fin k ⊕ R) :=
  (linearFormBlock read).family c k weights

/-- The per-form depth bound is independent of the number of forms. -/
theorem compileForms_spec {n k : ℕ} (c : Code X R) (read : Fin n → R)
    (weights : Fin k → Fin n → ℝ) :
    let f := compileForms c read weights
    (∀ input r, f.value input (.inr r) = c.value input r) ∧
      (∀ input j, f.value input (.inl j) = ∑ i, weights j i * c.value input (read i)) ∧
      (∀ r, f.portDepth (.inr r) = c.portDepth r) ∧
      (∀ j, f.portDepth (.inl j) ≤ maxReadDepth read c.portDepth + 1 + Nat.clog 2 n) ∧
      f.arithmeticCount ≤ c.arithmeticCount + (3 * n) * k :=
  (linearFormBlock read).family_spec c k weights

private def formOnBlock (n : ℕ) : Block X R ((Fin n → R) × (Fin n → ℝ)) where
  emit c ports data := compileForm c (ports ∘ data.1) data.2
  evaluate data val := ∑ i, data.2 i * val (data.1 i)
  depthBound data depth := maxReadDepth data.1 depth + 1 + Nat.clog 2 n
  arithmeticBound := 3 * n
  oldValue c ports data input s := (compileForm_spec c (ports ∘ data.1) data.2).1 input s
  newValue c ports data input := (compileForm_spec c (ports ∘ data.1) data.2).2.1 input
  oldDepth c ports data s := (compileForm_spec c (ports ∘ data.1) data.2).2.2.1 s
  newDepth c ports data := (compileForm_spec c (ports ∘ data.1) data.2).2.2.2.1
  programDepth c ports data := compileForm_program_depth c (ports ∘ data.1) data.2
  arithmeticCost c ports data := (compileForm_spec c (ports ∘ data.1) data.2).2.2.2.2

/-- Each independent form chooses its own list of referenced original ports. -/
def compileFormsOn {n k : ℕ} (c : Code X R) (reads : Fin k → Fin n → R)
    (weights : Fin k → Fin n → ℝ) : Code X (Fin k ⊕ R) :=
  (formOnBlock n).family c k (fun j => (reads j, weights j))

theorem compileFormsOn_spec {n k : ℕ} (c : Code X R) (reads : Fin k → Fin n → R)
    (weights : Fin k → Fin n → ℝ) :
    let f := compileFormsOn c reads weights
    (∀ input r, f.value input (.inr r) = c.value input r) ∧
      (∀ input j, f.value input (.inl j) = ∑ i, weights j i * c.value input (reads j i)) ∧
      (∀ r, f.portDepth (.inr r) = c.portDepth r) ∧
      (∀ j, f.portDepth (.inl j) ≤ maxReadDepth (reads j) c.portDepth + 1 + Nat.clog 2 n) ∧
      f.arithmeticCount ≤ c.arithmeticCount + (3 * n) * k :=
  (formOnBlock n).family_spec c k (fun j => (reads j, weights j))

theorem compileFormsOn_program_depth {n k : ℕ} (c : Code X R) (reads : Fin k → Fin n → R)
    (weights : Fin k → Fin n → ℝ) (d : ℕ)
    (h : ∀ j, maxReadDepth (reads j) c.portDepth + 1 + Nat.clog 2 n ≤ d) :
    (compileFormsOn c reads weights).program.depth ≤ max c.program.depth d :=
  (formOnBlock n).family_programDepth c k (fun j => (reads j, weights j)) d h

end MatrixComplexity.ArithmeticCircuitDepth
