import MatrixComplexityLean.DeltaMatrixCircuitProviders
import MatrixComplexityLean.DeltaChunkInverse

/-!
# Compiling a chunk of the Delta update

The keys, queries, and gates determine the precomputed triangular inverse
and the masked query-key matrix. Applying these to an incoming state gives
the chunk's readouts and its outgoing state.
-/

noncomputable section

namespace MatrixComplexity.DeltaRule.ChunkCircuit

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler
open scoped Matrix

variable {X P D M : Type*} {n : ℕ} [Fintype D] [Fintype M]

@[simp] private theorem constantWire_depth (c : Code X P) (v : ℝ) :
    (c.constantWire v).program.depth = c.program.depth := by
  simp [Code.constantWire, Gate.wireDepth, Gate.runWith]

@[simp] private theorem constantWire_portDepth_old (c : Code X P) (v : ℝ) (p : P) :
    (c.constantWire v).portDepth (some p) = c.portDepth p := c.portDepth_append_old (.constant v) p

abbrev TimeEntry (n : ℕ) := Fin n × Fin n
abbrev PreparedIndex (n : ℕ) := TimeEntry n ⊕ TimeEntry n
abbrev ReadoutEntry (n : ℕ) (M : Type*) := Fin n × M
abbrev StateEntry (D M : Type*) := D × M

structure DataPorts (n : ℕ) (D M P : Type*) where
  keys : Matrix (Fin n) D P
  queries : Matrix (Fin n) D P
  values : Matrix (Fin n) M P
  gate : Fin n → P

structure PreparedPorts (n : ℕ) (P : Type*) where
  inverse : Matrix (Fin n) (Fin n) P
  cross : Matrix (Fin n) (Fin n) P

def DataPorts.evaluate (w : DataPorts n D M P) (c : Code X P) (input : X → ℝ) : Chunk ℝ n D M where
  keys := evalMatrix c input w.keys
  queries := evalMatrix c input w.queries
  values := evalMatrix c input w.values
  gate := c.value input ∘ w.gate

def DataPorts.map {R : Type*} (w : DataPorts n D M P) (f : P → R) : DataPorts n D M R where
  keys i j := f (w.keys i j)
  queries i j := f (w.queries i j)
  values i j := f (w.values i j)
  gate := f ∘ w.gate

def PreparedPorts.named (n : ℕ) (P : Type*) : PreparedPorts n (PreparedIndex n ⊕ P) where
  inverse i j := .inl (.inl (i, j))
  cross i j := .inl (.inr (i, j))

/-- The two products depend on the original ports, even though the second
one is appended after the first one. -/
private def grams (g : MatrixProductCircuit (Fin n) D (Fin n)) (c : Code X P)
    (w : DataPorts n D M P) : Code X (TimeEntry n ⊕ (TimeEntry n ⊕ P)) :=
  let k := g.toMatrixProgram.inlineOn c (matrixProductInput w.keys w.keysᵀ)
  g.toMatrixProgram.inlineOn k
    (matrixProductInput (Matrix.of (fun i d => Sum.inr (w.queries i d))) (Matrix.of (fun d j => Sum.inr (w.keys j d))))

private def scaledGram (g : MatrixProductCircuit (Fin n) D (Fin n)) (c : Code X P)
    (w : DataPorts n D M P) : Code X (TimeEntry n ⊕ (TimeEntry n ⊕ (TimeEntry n ⊕ P))) :=
  zipMatrices .mul (grams g c w) (Matrix.of (fun i _ => .inr (.inr (w.gate i)))) (Matrix.of (fun i j => .inr (.inl (i, j))))

private def masked (g : MatrixProductCircuit (Fin n) D (Fin n)) (c : Code X P)
    (w : DataPorts n D M P) : Code X (TimeEntry n ⊕ (TimeEntry n ⊕ P)) :=
  let t := ((scaledGram g c w).constantWire 0).constantWire 1
  t.view (fun
    | .inl (i, j) =>
      if j < i then some (some (.inl (i, j))) else if i = j then none else some none
    | .inr (.inl (i, j)) => if j ≤ i then some (some (.inr (.inl (i, j)))) else some none
    | .inr (.inr p) => some (some (.inr (.inr (.inr p)))))

/-- Precompute the inverse of the gated strict Gram matrix and the masked
query-key product. The incoming state is not among these dependencies. -/
def precompute (g : MatrixProductCircuit (Fin n) D (Fin n)) (inv : UnitLowerInverseCircuit n)
    (c : Code X P) (w : DataPorts n D M P) : Code X (PreparedIndex n ⊕ P) :=
  let f := inv.toMatrixProgram.inlineOn (masked g c w) Sum.inl
  f.view (fun
    | .inl (.inl e) => .inl e
    | .inl (.inr e) => .inr (.inr (.inl e))
    | .inr p => .inr (.inr (.inr p)))

@[simp] private theorem masked_value_outer (g : MatrixProductCircuit (Fin n) D (Fin n))
    (c : Code X P) (w : DataPorts n D M P) (input : X → ℝ) (p : P) :
    (masked g c w).value input (.inr (.inr p)) = c.value input p := by
  simp [masked, scaledGram, grams]

private theorem masked_value_residualMatrix (g : MatrixProductCircuit (Fin n) D (Fin n))
    (c : Code X P) (w : DataPorts n D M P) (input : X → ℝ) (i j : Fin n) :
    (masked g c w).value input (.inl (i, j)) = (w.evaluate c input).residualMatrix i j := by
  by_cases h : j < i
  · have hne : i ≠ j := ne_of_gt h
    rw [Chunk.residualMatrix, Matrix.add_apply, Matrix.diagonal_mul]
    simp [masked, scaledGram, grams, -MatrixProgram.inlineOn_value_output, MatrixProductCircuit.inlineOn_mul, Matrix.mul_apply, evalMatrix, EntryOp.evaluate,
      DataPorts.evaluate, Chunk.residualMatrix, Chunk.strictLower, Matrix.diagonal_mul,
      Matrix.one_apply, Matrix.transpose_apply, h, hne]
  · by_cases hi : i = j <;>
      simp [masked, Chunk.residualMatrix, Chunk.strictLower, Matrix.diagonal_mul, Matrix.one_apply, h, hi]

private theorem masked_value_cross (g : MatrixProductCircuit (Fin n) D (Fin n))
    (c : Code X P) (w : DataPorts n D M P) (input : X → ℝ) (i j : Fin n) :
    (masked g c w).value input (.inr (.inl (i, j))) =
      Chunk.inclusiveLower ((w.evaluate c input).queries * (w.evaluate c input).keysᵀ) i j := by
  by_cases h : j ≤ i <;>
    simp [masked, scaledGram, grams, -MatrixProgram.inlineOn_value_output, MatrixProductCircuit.inlineOn_mul, Matrix.mul_apply, evalMatrix,
      DataPorts.evaluate, Chunk.inclusiveLower, Matrix.transpose_apply, h]

@[simp] theorem precompute_value_outer (g : MatrixProductCircuit (Fin n) D (Fin n))
    (inv : UnitLowerInverseCircuit n) (c : Code X P) (w : DataPorts n D M P)
    (input : X → ℝ) (p : P) : (precompute g inv c w).value input (.inr p) = c.value input p := by
  simp [precompute]

theorem precompute_cross (g : MatrixProductCircuit (Fin n) D (Fin n)) (inv : UnitLowerInverseCircuit n)
    (c : Code X P) (w : DataPorts n D M P) (input : X → ℝ) :
    evalMatrix (precompute g inv c w) input (PreparedPorts.named n P).cross =
      Chunk.inclusiveLower ((w.evaluate c input).queries * (w.evaluate c input).keysᵀ) := by
  ext i j
  simpa [evalMatrix, precompute, PreparedPorts.named] using masked_value_cross g c w input i j

theorem precompute_leftInverse (g : MatrixProductCircuit (Fin n) D (Fin n))
    (inv : UnitLowerInverseCircuit n) (c : Code X P) (w : DataPorts n D M P) (input : X → ℝ) :
    evalMatrix (precompute g inv c w) input (PreparedPorts.named n P).inverse *
      (w.evaluate c input).residualMatrix = 1 := by
  let C := w.evaluate c input
  have hUnit : UnitLowerTriangular C.residualMatrix :=
    ⟨C.residualMatrix_diagonal, by intro i j h; exact C.residualMatrix_above h⟩
  have hInput : (masked g c w).value input ∘ Sum.inl = fun e => C.residualMatrix e.1 e.2 := by
    funext e
    exact masked_value_residualMatrix g c w input e.1 e.2
  have hEval : evalMatrix (precompute g inv c w) input (PreparedPorts.named n P).inverse =
      inv.toMatrixProgram.evaluate (fun e => C.residualMatrix e.1 e.2) := by
    ext i j
    simp [evalMatrix, precompute, PreparedPorts.named, hInput]
  rw [hEval]
  exact inv.leftInverse C.residualMatrix hUnit

theorem precompute_work (g : MatrixProductCircuit (Fin n) D (Fin n)) (inv : UnitLowerInverseCircuit n)
    (c : Code X P) (w : DataPorts n D M P) :
    (precompute g inv c w).arithmeticCount = c.arithmeticCount + 2 * g.program.arithmeticCount +
      n * n + inv.program.arithmeticCount := by
  simp [precompute, masked, scaledGram, grams, Code.constantWire, Gate.arithmeticCost,
    Fintype.card_prod]
  omega

@[simp] theorem precompute_portDepth_outer (g : MatrixProductCircuit (Fin n) D (Fin n))
    (inv : UnitLowerInverseCircuit n) (c : Code X P) (w : DataPorts n D M P) (p : P) :
    (precompute g inv c w).portDepth (.inr p) = c.portDepth p := by
  simp [precompute, masked, scaledGram, grams]

theorem precompute_depth_le (g : MatrixProductCircuit (Fin n) D (Fin n))
    (inv : UnitLowerInverseCircuit n) (c : Code X P) (w : DataPorts n D M P) :
    (precompute g inv c w).program.depth ≤ c.program.depth + 2 * g.depthBound + 1 + inv.depthBound := by
  have h : (precompute g inv c w).program.depth ≤
      c.program.depth + g.depthBound + g.depthBound + 1 + inv.depthBound := by
    simp only [precompute, masked, Code.depth_view, constantWire_depth, scaledGram, grams]
    refine (MatrixProgram.inlineOn_depth_le_add _ _ _).trans (Nat.add_le_add_right ?_ _)
    change (((scaledGram g c w).constantWire 0).constantWire 1).program.depth ≤ _
    rw [constantWire_depth, constantWire_depth]
    unfold scaledGram
    refine (zipMatrices_program_depth_le_add (I := Fin n) (J := Fin n) .mul (grams g c w)
      (Matrix.of (fun i _ => .inr (.inr (w.gate i)))) (Matrix.of (fun i j => .inr (.inl (i,j))))).trans
        (Nat.add_le_add_right ?_ _)
    unfold grams
    refine (MatrixProgram.inlineOn_depth_le_add _ _ _).trans (Nat.add_le_add_right ?_ _)
    exact MatrixProgram.inlineOn_depth_le_add _ _ _
  omega

/-- Both Gram products are fed directly from the original key and query
ports. Their depths enter the bound only once. -/
theorem precompute_depth_le_of_ports (g : MatrixProductCircuit (Fin n) D (Fin n))
    (inv : UnitLowerInverseCircuit n) (c : Code X P) (w : DataPorts n D M P) (d : ℕ)
    (hK : ∀ i a, c.portDepth (w.keys i a) ≤ d) (hQ : ∀ i a, c.portDepth (w.queries i a) ≤ d)
    (hGate : ∀ i, c.portDepth (w.gate i) ≤ d) :
    (precompute g inv c w).program.depth ≤ max c.program.depth (d + g.depthBound + 1 + inv.depthBound) := by
  let kRead := matrixProductInput w.keys w.keysᵀ
  let kk := g.toMatrixProgram.inlineOn c kRead
  let qRead := matrixProductInput (Matrix.of (fun i a => (Sum.inr (w.queries i a) : TimeEntry n ⊕ P)))
    (Matrix.of (fun a j => Sum.inr (w.keys j a)))
  let both := grams g c w
  let gate : Matrix (Fin n) (Fin n) (TimeEntry n ⊕ (TimeEntry n ⊕ P)) := fun i _ => .inr (.inr (w.gate i))
  let gram : Matrix (Fin n) (Fin n) (TimeEntry n ⊕ (TimeEntry n ⊕ P)) := fun i j => .inr (.inl (i, j))
  let dGram := d + g.depthBound
  let dMask := dGram + 1
  have hk : ∀ a, c.portDepth (kRead a) ≤ d := by
    intro a
    cases a with
    | inl p => exact hK p.1 p.2
    | inr p => exact hK p.2 p.1
  have hq : ∀ a, kk.portDepth (qRead a) ≤ d := by
    intro a
    cases a with
    | inl p => simpa [qRead, matrixProductInput, kk] using hQ p.1 p.2
    | inr p => simpa [qRead, matrixProductInput, kk] using hK p.2 p.1
  have hkk : kk.program.depth ≤ max c.program.depth dGram := g.toMatrixProgram.inlineOn_depth_le c kRead d hk
  have hboth : both.program.depth ≤ max c.program.depth dGram :=
    (g.toMatrixProgram.inlineOn_depth_le kk qRead d hq).trans (max_le hkk (le_max_right _ _))
  have hgate (i j : Fin n) : both.portDepth (gate i j) ≤ dGram := by
    have hv := (hGate i).trans (Nat.le_add_right d g.depthBound)
    simpa [both, grams, gate] using hv
  have hgram (i j : Fin n) : both.portDepth (gram i j) ≤ dGram := by
    have hv := g.toMatrixProgram.inlineOn_portDepth_output_le c kRead d hk i j
    simpa [both, grams, gram, kRead] using hv
  have hscaled : (scaledGram g c w).program.depth ≤ max c.program.depth dMask :=
    (zipMatrices_program_depth_le .mul both gate gram dGram hgate hgram).trans
      (max_le (hboth.trans (max_le_max le_rfl (Nat.le_succ _))) (le_max_right _ _))
  have hmasked : (masked g c w).program.depth ≤ max c.program.depth dMask := by
    simpa only [masked, Code.depth_view, constantWire_depth] using hscaled
  have hInput (e : TimeEntry n) : (masked g c w).portDepth (.inl e) ≤ dMask := by
    obtain ⟨i, j⟩ := e
    by_cases h : j < i
    · have he : (scaledGram g c w).portDepth (.inl (i, j)) ≤ dMask := by
        change (zipMatrices .mul both gate gram).portDepth (.inl (i, j)) ≤ dMask
        rw [zipMatrices_depth_entry]
        exact Nat.add_le_add_right (max_le (hgate i j) (hgram i j)) _
      simpa [masked, h] using he
    · by_cases he : i = j <;> simp [masked, h, he]
  have hInv := inv.toMatrixProgram.inlineOn_depth_le (masked g c w) Sum.inl dMask hInput
  exact hInv.trans (max_le (hmasked.trans (max_le_max le_rfl (Nat.le_add_right _ _))) (le_max_right _ _))

theorem precompute_divisionFree (g : MatrixProductCircuit (Fin n) D (Fin n))
    (inv : UnitLowerInverseCircuit n) (c : Code X P) (w : DataPorts n D M P) (hc : c.DivisionFree) :
    (precompute g inv c w).DivisionFree := by
  unfold precompute
  rw [Code.divisionFree_view]
  apply MatrixProgram.inlineOn_divisionFree
  simp only [masked, Code.divisionFree_view, Code.divisionFree_constantWire, scaledGram]
  apply zipMatrices_divisionFree
  unfold grams
  exact MatrixProgram.inlineOn_divisionFree _ _ _ (MatrixProgram.inlineOn_divisionFree _ _ _ hc)

private def stateRhs (m : MatrixProductCircuit (Fin n) D M) (c : Code X P)
    (w : DataPorts n D M P) (H : Matrix D M P) : Code X (ReadoutEntry n M ⊕ P) :=
  let kh := m.toMatrixProgram.inlineOn c (matrixProductInput w.keys H)
  let diff := zipMatrices .sub kh (Matrix.of (fun i j => .inr (w.values i j))) (Matrix.of (fun i j => .inl (i, j)))
  let rhs := zipMatrices .mul diff (Matrix.of (fun i _ => .inr (.inr (w.gate i)))) (Matrix.of (fun i j => .inl (i, j)))
  rhs.view (fun
    | .inl e => .inl e
    | .inr p => .inr (.inr (.inr p)))

private def solve (m : MatrixProductCircuit (Fin n) D M) (t : MatrixProductCircuit (Fin n) (Fin n) M)
    (c : Code X P) (w : DataPorts n D M P) (pre : PreparedPorts n P) (H : Matrix D M P) :
    Code X (ReadoutEntry n M ⊕ P) :=
  let rhs := stateRhs m c w H
  let z := t.toMatrixProgram.inlineOn rhs
    (matrixProductInput (Matrix.of (fun i j => .inr (pre.inverse i j))) (Matrix.of (fun i j => .inl (i, j))))
  z.view (fun
    | .inl e => .inl e
    | .inr p => .inr (.inr p))

@[simp] private theorem stateRhs_value_outer (m : MatrixProductCircuit (Fin n) D M) (c : Code X P)
    (w : DataPorts n D M P) (H : Matrix D M P) (input : X → ℝ) (p : P) :
    (stateRhs m c w H).value input (.inr p) = c.value input p := by simp [stateRhs]

private theorem stateRhs_value (m : MatrixProductCircuit (Fin n) D M) (c : Code X P)
    (w : DataPorts n D M P) (H : Matrix D M P) (input : X → ℝ) (i : Fin n) (j : M) :
    (stateRhs m c w H).value input (.inl (i, j)) =
      (Matrix.diagonal (w.evaluate c input).gate *
        ((w.evaluate c input).values - (w.evaluate c input).keys * evalMatrix c input H)) i j := by
  rw [Matrix.diagonal_mul]
  simp [stateRhs, EntryOp.evaluate, -MatrixProgram.inlineOn_value_output, MatrixProductCircuit.inlineOn_mul, Matrix.mul_apply, Matrix.diagonal_mul,
    Matrix.sub_apply, DataPorts.evaluate, evalMatrix]

private theorem stateRhs_depth_le (m : MatrixProductCircuit (Fin n) D M) (c : Code X P)
    (w : DataPorts n D M P) (H : Matrix D M P) :
    (stateRhs m c w H).program.depth ≤ c.program.depth + m.depthBound + 1 + 1 := by
  simp only [stateRhs, Code.depth_view]
  refine (zipMatrices_program_depth_le_add _ _ _ _).trans (Nat.add_le_add_right ?_ _)
  refine (zipMatrices_program_depth_le_add _ _ _ _).trans (Nat.add_le_add_right ?_ _)
  exact MatrixProgram.inlineOn_depth_le_add _ _ _

private theorem solve_depth_le (m : MatrixProductCircuit (Fin n) D M)
    (t : MatrixProductCircuit (Fin n) (Fin n) M) (c : Code X P) (w : DataPorts n D M P)
    (pre : PreparedPorts n P) (H : Matrix D M P) :
    (solve m t c w pre H).program.depth ≤ c.program.depth + m.depthBound + 1 + 1 + t.depthBound := by
  simp only [solve, Code.depth_view]
  exact (MatrixProgram.inlineOn_depth_le_add _ _ _).trans
    (Nat.add_le_add_right (stateRhs_depth_le m c w H) _)

@[simp] private theorem solve_value_outer (m : MatrixProductCircuit (Fin n) D M)
    (t : MatrixProductCircuit (Fin n) (Fin n) M) (c : Code X P) (w : DataPorts n D M P)
    (pre : PreparedPorts n P) (H : Matrix D M P) (input : X → ℝ) (p : P) :
    (solve m t c w pre H).value input (.inr p) = c.value input p := by simp [solve]

private theorem solve_value_residual (m : MatrixProductCircuit (Fin n) D M)
    (t : MatrixProductCircuit (Fin n) (Fin n) M) (c : Code X P) (w : DataPorts n D M P)
    (pre : PreparedPorts n P) (H : Matrix D M P) (input : X → ℝ)
    (hinv : evalMatrix c input pre.inverse * (w.evaluate c input).residualMatrix = 1) (i : Fin n) (j : M) :
    (solve m t c w pre H).value input (.inl (i, j)) = (w.evaluate c input).residuals (evalMatrix c input H) i j := by
  let C := w.evaluate c input
  let S := evalMatrix c input H
  have hLeft : evalMatrix (stateRhs m c w H) input (Matrix.of (fun i j => Sum.inr (pre.inverse i j))) =
      evalMatrix c input pre.inverse := by ext i j; simp [evalMatrix]
  have hRight : evalMatrix (stateRhs m c w H) input (Matrix.of (fun i j => Sum.inl (i, j))) =
      C.residualMatrix * C.residuals S := by
    rw [C.residualMatrix_mul_residuals]
    ext i j
    exact stateRhs_value m c w H input i j
  simp only [solve, Code.value_view, MatrixProductCircuit.inlineOn_mul, hLeft, hRight]
  rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]

/-- Apply the state-dependent part, keeping the original ports available.
The first output family is the readout and the second is the next state. -/
def apply (m : MatrixProductCircuit (Fin n) D M) (t : MatrixProductCircuit (Fin n) (Fin n) M)
    (v : MatrixProductCircuit D (Fin n) M) (c : Code X P)
    (w : DataPorts n D M P) (pre : PreparedPorts n P) (H : Matrix D M P) :
    Code X (ReadoutEntry n M ⊕ (StateEntry D M ⊕ P)) :=
  let z := solve m t c w pre H
  let qh := m.toMatrixProgram.inlineOn z
    (matrixProductInput (Matrix.of (fun i d => .inr (w.queries i d))) (Matrix.of (fun d j => .inr (H d j))))
  let yz := t.toMatrixProgram.inlineOn qh
    (matrixProductInput (Matrix.of (fun i j => .inr (.inr (pre.cross i j)))) (Matrix.of (fun i j => .inr (.inl (i, j)))))
  let wz := v.toMatrixProgram.inlineOn yz
    (matrixProductInput (Matrix.of (fun d i => .inr (.inr (.inr (w.keys i d)))))
      (Matrix.of (fun i j => .inr (.inr (.inl (i, j))))))
  let y := zipMatrices .add wz (Matrix.of (fun i j => .inr (.inr (.inl (i, j))))) (Matrix.of (fun i j => .inr (.inl (i, j))))
  let state := zipMatrices .add y (Matrix.of (fun d j => .inr (.inr (.inr (.inr (.inr (H d j)))))))
    (Matrix.of (fun d j => .inr (.inl (d, j))))
  state.view (fun
    | .inl e => .inr (.inl e)
    | .inr (.inl e) => .inl e
    | .inr (.inr p) => .inr (.inr (.inr (.inr (.inr (.inr p))))))

@[simp] theorem apply_value_outer (m : MatrixProductCircuit (Fin n) D M)
    (t : MatrixProductCircuit (Fin n) (Fin n) M) (v : MatrixProductCircuit D (Fin n) M) (c : Code X P)
    (w : DataPorts n D M P) (pre : PreparedPorts n P) (H : Matrix D M P) (input : X → ℝ) (p : P) :
    (apply m t v c w pre H).value input (.inr (.inr p)) = c.value input p := by simp [apply]

theorem apply_value_readout (m : MatrixProductCircuit (Fin n) D M)
    (t : MatrixProductCircuit (Fin n) (Fin n) M) (v : MatrixProductCircuit D (Fin n) M) (c : Code X P)
    (w : DataPorts n D M P) (pre : PreparedPorts n P) (H : Matrix D M P) (input : X → ℝ)
    (hinv : evalMatrix c input pre.inverse * (w.evaluate c input).residualMatrix = 1)
    (hcross : evalMatrix c input pre.cross =
      Chunk.inclusiveLower ((w.evaluate c input).queries * (w.evaluate c input).keysᵀ)) (i : Fin n) (j : M) :
    (apply m t v c w pre H).value input (.inl (i, j)) = (w.evaluate c input).readouts (evalMatrix c input H) i j := by
  rw [Chunk.readouts_eq]
  have hentry (i j : Fin n) : c.value input (pre.cross i j) =
      Chunk.inclusiveLower ((w.evaluate c input).queries * (w.evaluate c input).keysᵀ) i j :=
    congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) hcross
  simp [apply, -MatrixProgram.inlineOn_value_output, MatrixProductCircuit.inlineOn_mul, Matrix.mul_apply, EntryOp.evaluate, Matrix.add_apply,
    evalMatrix, DataPorts.evaluate, solve_value_residual m t c w pre H input hinv, hentry]

theorem apply_value_state (m : MatrixProductCircuit (Fin n) D M)
    (t : MatrixProductCircuit (Fin n) (Fin n) M) (v : MatrixProductCircuit D (Fin n) M) (c : Code X P)
    (w : DataPorts n D M P) (pre : PreparedPorts n P) (H : Matrix D M P) (input : X → ℝ)
    (hinv : evalMatrix c input pre.inverse * (w.evaluate c input).residualMatrix = 1) (d : D) (j : M) :
    (apply m t v c w pre H).value input (.inr (.inl (d, j))) =
      (w.evaluate c input).prefixState (evalMatrix c input H) n d j := by
  rw [Chunk.outgoingState_eq]
  simp [apply, -MatrixProgram.inlineOn_value_output, MatrixProductCircuit.inlineOn_mul, Matrix.mul_apply, EntryOp.evaluate, Matrix.add_apply, Matrix.transpose_apply,
    evalMatrix, DataPorts.evaluate, solve_value_residual m t c w pre H input hinv]

theorem apply_work (m : MatrixProductCircuit (Fin n) D M)
    (t : MatrixProductCircuit (Fin n) (Fin n) M) (v : MatrixProductCircuit D (Fin n) M) (c : Code X P)
    (w : DataPorts n D M P) (pre : PreparedPorts n P) (H : Matrix D M P) :
    (apply m t v c w pre H).arithmeticCount = c.arithmeticCount + 2 * m.program.arithmeticCount +
      2 * t.program.arithmeticCount + v.program.arithmeticCount + 3 * Fintype.card (ReadoutEntry n M) +
      Fintype.card (StateEntry D M) := by
  simp [apply, solve, stateRhs]
  omega

@[simp] theorem apply_portDepth_outer (m : MatrixProductCircuit (Fin n) D M)
    (t : MatrixProductCircuit (Fin n) (Fin n) M) (v : MatrixProductCircuit D (Fin n) M) (c : Code X P)
    (w : DataPorts n D M P) (pre : PreparedPorts n P) (H : Matrix D M P) (p : P) :
    (apply m t v c w pre H).portDepth (.inr (.inr p)) = c.portDepth p := by
  simp [apply, solve, stateRhs]

theorem apply_depth_le (m : MatrixProductCircuit (Fin n) D M)
    (t : MatrixProductCircuit (Fin n) (Fin n) M) (v : MatrixProductCircuit D (Fin n) M) (c : Code X P)
    (w : DataPorts n D M P) (pre : PreparedPorts n P) (H : Matrix D M P) :
    (apply m t v c w pre H).program.depth ≤
      c.program.depth + 2 * m.depthBound + 2 * t.depthBound + v.depthBound + 4 := by
  have h : (apply m t v c w pre H).program.depth ≤ c.program.depth +
      m.depthBound + 1 + 1 + t.depthBound + m.depthBound + t.depthBound + v.depthBound + 1 + 1 := by
    simp only [apply, Code.depth_view]
    refine (zipMatrices_program_depth_le_add _ _ _ _).trans (Nat.add_le_add_right ?_ _)
    refine (zipMatrices_program_depth_le_add _ _ _ _).trans (Nat.add_le_add_right ?_ _)
    refine (MatrixProgram.inlineOn_depth_le_add _ _ _).trans (Nat.add_le_add_right ?_ _)
    refine (MatrixProgram.inlineOn_depth_le_add _ _ _).trans (Nat.add_le_add_right ?_ _)
    refine (MatrixProgram.inlineOn_depth_le_add _ _ _).trans (Nat.add_le_add_right ?_ _)
    exact solve_depth_le m t c w pre H
  omega

theorem apply_divisionFree (m : MatrixProductCircuit (Fin n) D M)
    (t : MatrixProductCircuit (Fin n) (Fin n) M) (v : MatrixProductCircuit D (Fin n) M) (c : Code X P)
    (w : DataPorts n D M P) (pre : PreparedPorts n P) (H : Matrix D M P) (hc : c.DivisionFree) :
    (apply m t v c w pre H).DivisionFree := by
  simp only [apply, solve, stateRhs, Code.divisionFree_view]
  repeat' first | apply zipMatrices_divisionFree | apply MatrixProgram.inlineOn_divisionFree
  exact hc

/-- Compile both phases of a chunk and expose its readouts and state. -/
def compile (g : MatrixProductCircuit (Fin n) D (Fin n)) (inv : UnitLowerInverseCircuit n)
    (m : MatrixProductCircuit (Fin n) D M) (t : MatrixProductCircuit (Fin n) (Fin n) M)
    (v : MatrixProductCircuit D (Fin n) M) (c : Code X P) (w : DataPorts n D M P)
    (H : Matrix D M P) : Code X (ReadoutEntry n M ⊕ (StateEntry D M ⊕ P)) :=
  let prepared := precompute g inv c w
  let f := apply m t v prepared (w.map Sum.inr) (PreparedPorts.named n P) (fun d j => .inr (H d j))
  f.view (fun
    | .inl e => .inl e
    | .inr (.inl e) => .inr (.inl e)
    | .inr (.inr p) => .inr (.inr (.inr p)))

theorem compile_correct (g : MatrixProductCircuit (Fin n) D (Fin n)) (inv : UnitLowerInverseCircuit n)
    (m : MatrixProductCircuit (Fin n) D M) (t : MatrixProductCircuit (Fin n) (Fin n) M)
    (v : MatrixProductCircuit D (Fin n) M) (c : Code X P) (w : DataPorts n D M P)
    (H : Matrix D M P) (input : X → ℝ) :
    let f := compile g inv m t v c w H
    let chunk := w.evaluate c input
    let state := evalMatrix c input H
    (∀ i j, f.value input (.inl (i, j)) = chunk.readouts state i j) ∧
      (∀ d j, f.value input (.inr (.inl (d, j))) = chunk.prefixState state n d j) := by
  let prepared := precompute g inv c w
  let lifted : DataPorts n D M (PreparedIndex n ⊕ P) := w.map Sum.inr
  let pre := PreparedPorts.named n P
  let liftedH : Matrix D M (PreparedIndex n ⊕ P) := fun d j => .inr (H d j)
  have hChunk : lifted.evaluate prepared input = w.evaluate c input := by
    simp [lifted, prepared, DataPorts.evaluate, DataPorts.map, Function.comp_def]
    refine ⟨?_,?_,?_⟩ <;> ext i j <;> simp [evalMatrix]
  have hState : evalMatrix prepared input liftedH = evalMatrix c input H := by
    ext d j
    simp [evalMatrix, prepared, liftedH]
  have hInverse : evalMatrix prepared input pre.inverse * (lifted.evaluate prepared input).residualMatrix = 1 := by
    rw [hChunk]
    exact precompute_leftInverse g inv c w input
  have hCross : evalMatrix prepared input pre.cross =
      Chunk.inclusiveLower ((lifted.evaluate prepared input).queries * (lifted.evaluate prepared input).keysᵀ) := by
    rw [hChunk]
    exact precompute_cross g inv c w input
  constructor
  · intro i j
    simpa only [hChunk, hState] using!
      apply_value_readout m t v prepared lifted pre liftedH input hInverse hCross i j
  · intro d j
    simpa only [hChunk, hState] using!
      apply_value_state m t v prepared lifted pre liftedH input hInverse d j

theorem compile_divisionFree (g : MatrixProductCircuit (Fin n) D (Fin n)) (inv : UnitLowerInverseCircuit n)
    (m : MatrixProductCircuit (Fin n) D M) (t : MatrixProductCircuit (Fin n) (Fin n) M)
    (v : MatrixProductCircuit D (Fin n) M) (c : Code X P) (w : DataPorts n D M P)
    (H : Matrix D M P) (hc : c.DivisionFree) : (compile g inv m t v c w H).DivisionFree := by
  simp only [compile, Code.divisionFree_view]
  exact apply_divisionFree _ _ _ _ _ _ _ (precompute_divisionFree g inv c w hc)

end MatrixComplexity.DeltaRule.ChunkCircuit
