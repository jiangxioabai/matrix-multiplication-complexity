import MatrixComplexityLean.PreprocessedProductLift
import MatrixComplexityLean.PreprocessedSpecialization
import MatrixComplexityLean.VerificationReverseCompiler
import MatrixComplexityLean.CoefficientRankIndex
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The actual exp/log gate trace and the cache-direction rank lift

The trace records the input wire of each exponential gate and the
output wire of each logarithm gate. Replacing constants by cache
slots keeps those wires and the charged operations. A fixed rational
projection of this trace on open query and key domains implies a
matrix multiplication rank bound for a differentiable cache witness.
-/

namespace MatrixComplexity.PreprocessedAttention

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler
open BilinearAlgorithms Filter Set
open scoped BigOperators Matrix Matrix.Norms.Elementwise Topology

noncomputable section

section SourceTrace

variable {X C : Type*}

def gateTracePorts {n : ℕ} : Instruction X n → List (Fin (n + 1))
  | .exp a => [a.succ]
  | .log _ => [0]
  | _ => []

/-- There is one list entry per transcendental gate, even when
several gates use the same wire. The indices are original registers. -/
def expLogTracePorts {n : ℕ} : Source X n → List (Fin n)
  | .empty => []
  | .push prev g => gateTracePorts g ++ (expLogTracePorts prev).map Fin.succ

theorem expLogTracePorts_length_le_nonlinearCount {n : ℕ} (P : Source X n) :
    (expLogTracePorts P).length ≤ P.toProgram.nonlinearCount := by
  induction P with
  | empty => exact le_rfl
  | push prev g ih =>
    cases g <;>
      simp only [expLogTracePorts, gateTracePorts, List.length_append, List.length_map, List.length_cons,
        List.length_nil, Source.toProgram, Instruction.toGate, Program.nonlinearCount, Gate.nonlinearCost] <;> omega

def cacheGate {n : ℕ} (newSlot : C) : Instruction X n → Instruction (X ⊕ C) n
  | .constant _ => .input (.inr newSlot)
  | .input x => .input (.inl x)
  | .add a b => .add a b
  | .sub a b => .sub a b
  | .mul a b => .mul a b
  | .div a b => .div a b
  | .exp a => .exp a
  | .log a => .log a

/-- Reinterpret each constant leaf as a cache parameter. Source and
target use the same indices for all registers. -/
def liftCacheSlots {n : ℕ} (P : Source X n) (slot : Fin n → C) : Source (X ⊕ C) n :=
  match P with
  | .empty => .empty
  | .push prev g => .push (liftCacheSlots prev (slot ∘ Fin.succ)) (cacheGate (slot 0) g)

def cacheParametrizedSource {n : ℕ} (P : Source X n) : Source (X ⊕ Fin n) n :=
  liftCacheSlots P id

theorem expLogTracePorts_liftCacheSlots {n : ℕ} (P : Source X n) (slot : Fin n → C) :
    expLogTracePorts (liftCacheSlots P slot) = expLogTracePorts P := by
  induction P with
  | empty => rfl
  | push prev g ih =>
    cases g <;> simp [liftCacheSlots, expLogTracePorts, gateTracePorts, cacheGate, ih]

theorem liftCacheSlots_arithmeticCount {n : ℕ} (P : Source X n) (slot : Fin n → C) :
    (liftCacheSlots P slot).toProgram.arithmeticCount = P.toProgram.arithmeticCount := by
  induction P with
  | empty => rfl
  | push prev g ih =>
    cases g <;>
      simp [liftCacheSlots, cacheGate, Source.toProgram, Instruction.toGate, Program.arithmeticCount,
        Gate.arithmeticCost, ih]

theorem liftCacheSlots_nonlinearCount {n : ℕ} (P : Source X n) (slot : Fin n → C) :
    (liftCacheSlots P slot).toProgram.nonlinearCount = P.toProgram.nonlinearCount := by
  induction P with
  | empty => rfl
  | push prev g ih =>
    cases g <;>
      simp [liftCacheSlots, cacheGate, Source.toProgram, Instruction.toGate, Program.nonlinearCount,
        Gate.nonlinearCost, ih]

def savedGateConstants {n : ℕ} : Source X n → Fin n → ℝ
  | .empty => Fin.elim0
  | .push prev g => Fin.cons (match g with | .constant a => a | _ => 0) (savedGateConstants prev)

/-- Feeding back the original constants restores every original
register, including the operands of the exp/log trace. -/
theorem liftCacheSlots_eval_of_saved {n : ℕ} (P : Source X n) (slot : Fin n → C)
    (input : X → ℝ) (cache : C → ℝ) (hcache : ∀ r, cache (slot r) = savedGateConstants P r) :
    (liftCacheSlots P slot).toProgram.eval (Sum.elim input cache) = P.toProgram.eval input := by
  induction P with
  | empty => rfl
  | push prev g ih =>
    have hprev (r : Fin _) : cache ((slot ∘ Fin.succ) r) = savedGateConstants prev r := hcache r.succ
    have he := ih (slot ∘ Fin.succ) hprev
    funext i
    refine Fin.cases ?_ (fun r => ?_) i
    · change (cacheGate (slot 0) g).toGate.runWith id (Sum.elim input cache)
        (· + ·) (· - ·) Unary.value Binary.value
        ((liftCacheSlots prev (slot ∘ Fin.succ)).toProgram.eval (Sum.elim input cache)) =
      g.toGate.runWith id input (· + ·) (· - ·) Unary.value Binary.value (prev.toProgram.eval input)
      rw [he]
      cases g with
      | constant a => exact hcache 0
      | _ => rfl
    · exact congrFun he r

theorem cacheParametrizedSource_eval_saved {n : ℕ} (P : Source X n) (input : X → ℝ) :
    (cacheParametrizedSource P).toProgram.eval (Sum.elim input (savedGateConstants P)) =
      P.toProgram.eval input :=
  liftCacheSlots_eval_of_saved P id input (savedGateConstants P) (fun _ => rfl)

/-- The actual trace of the fixed topology at the supplied cache
parameters, in the same order as the list of original trace ports. -/
def parametrizedTrace {s : ℕ} (P : Source X s) (x : X → ℝ) (cache : Fin s → ℝ) :
    Fin (expLogTracePorts P).length → ℝ :=
  fun h => (cacheParametrizedSource P).toProgram.eval (Sum.elim x cache) ((expLogTracePorts P).get h)

theorem parametrizedTrace_saved {s : ℕ} (P : Source X s) (x : X → ℝ) :
    parametrizedTrace P x (savedGateConstants P) =
      fun h => P.toProgram.eval x ((expLogTracePorts P).get h) := by
  unfold parametrizedTrace
  rw [cacheParametrizedSource_eval_saved]

end SourceTrace

section FullKeyLift

abbrev QueryMatrix (b d : ℕ) := Matrix (Fin b) (Fin d) ℝ
abbrev FullKeyMatrix (n d : ℕ) := Matrix (Fin (n + 1)) (Fin d) ℝ

/-- A perturbation of a single nonreference key coordinate. -/
def tailKeyUnit {d n : ℕ} (j : Fin d × Fin n) : FullKeyMatrix n d :=
  Matrix.single j.2.succ j.1 1

theorem referenceKeyDifferences_add_tailKeyUnit {d n : ℕ} (K : FullKeyMatrix n d)
    (j : Fin d × Fin n) (t : ℝ) :
    referenceKeyDifferences (K + t • tailKeyUnit j) =
      referenceKeyDifferences K + t • Matrix.single j.1 j.2 1 := by
  ext u r
  have h₀ : tailKeyUnit j 0 u = 0 := by
    unfold tailKeyUnit
    exact Matrix.single_apply_of_row_ne (Fin.succ_ne_zero j.2) j.1 u 1
  have h₁ : tailKeyUnit j r.succ u = Matrix.single j.1 j.2 (1 : ℝ) u r := by
    simp only [tailKeyUnit, Matrix.single_apply, (Fin.succ_injective n).eq_iff, and_comm]
  simp only [referenceKeyDifferences, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h₀, h₁]
  ring

private theorem program_nonlinearCount_le_arithmeticCount {X : Type*} {n : ℕ} (P : Program X n) :
    P.nonlinearCount ≤ P.arithmeticCount := by
  induction P with
  | empty => exact le_rfl
  | push prev g ih =>
    cases g <;> simp only [Program.nonlinearCount, Program.arithmeticCount, Gate.nonlinearCost,
      Gate.arithmeticCost] <;> omega

/-- Rank extraction from the paper's fixed rational projection of an
actual gate trace. The smooth cache witness is only required to be
differentiable at the selected key matrix. -/
theorem actualSource_fixedTrace_projection_rank {b d n s : ℕ}
    (P : Source (Fin b × Fin d) s) (Q Q₀ : QueryMatrix b d) (K : FullKeyMatrix n d)
    (U : Set (QueryMatrix b d)) (V : Set (FullKeyMatrix n d))
    (hU : IsOpen U) (hV : IsOpen V) (hQ : Q ∈ U) (hK : K ∈ V)
    (cache : FullKeyMatrix n d → Fin s → ℝ)
    (hcache : ∀ a, DifferentiableAt ℝ (fun L => cache L a) K)
    (A : (Fin b × Fin n) → Fin (expLogTracePorts P).length → ℚ)
    (hregular : (cacheParametrizedSource P).toProgram.StandardRegularAt
      (Sum.elim (fun ij => Q ij.1 ij.2) (cache K)))
    (hproject : ∀ (S : QueryMatrix b d), S ∈ U → ∀ (L : FullKeyMatrix n d), L ∈ V →
      ∀ o : Fin b × Fin n,
        (S * referenceKeyDifferences L) o.1 o.2 - (Q₀ * referenceKeyDifferences L) o.1 o.2 =
          ∑ h, (A o h : ℝ) *
            (parametrizedTrace P (fun ij => S ij.1 ij.2) (cache L) h -
              parametrizedTrace P (fun ij => Q₀ ij.1 ij.2) (cache L) h)) :
    CoefficientRankAtMost (coefficientTensor (matrixProductPairing (K := ℝ) (m := b) (n := d) (p := n)))
      (2 * P.toProgram.nonlinearCount) := by
  let T := (cacheParametrizedSource P).toProgram
  let weight := fun o h => (A o h : ℝ)
  let port := fun h : Fin (expLogTracePorts P).length => (expLogTracePorts P).get h
  let path (j : Fin d × Fin n) (t : ℝ) := K + t • tailKeyUnit j
  let slots (j : Fin d × Fin n) (t : ℝ) := cache (path j t)
  let direction (j : Fin d × Fin n) (a : Fin s) := fderiv ℝ (fun L => cache L a) K (tailKeyUnit j)
  let offset (j : Fin d × Fin n) (t : ℝ) (o : Fin b × Fin n) :=
    (∑ h, weight o h * parametrizedTrace P (fun ij => Q₀ ij.1 ij.2) (slots j t) h) -
      (Q₀ * referenceKeyDifferences (path j t)) o.1 o.2
  have hzero (j : Fin d × Fin n) (a : Fin s) : slots j 0 a = cache K a := by
    simp [slots, path]
  have hderiv (j : Fin d × Fin n) (a : Fin s) : HasDerivAt (fun t => slots j t a) (direction j a) 0 := by
    have hp : HasDerivAt (path j) (tailKeyUnit j) (0 : ℝ) := by
      simpa only [path, one_smul] using! (((hasDerivAt_id' (0 : ℝ)).smul_const (tailKeyUnit j)).const_add K)
    exact (hcache a).hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hp (by simp [path])
  have projected := rectangularScoreProjection_rank T port weight Q (referenceKeyDifferences K) (cache K)
    slots direction hzero hderiv hregular offset
  have hbound : CoefficientRankAtMost
      (coefficientTensor (matrixProductPairing (K := ℝ) (m := b) (n := d) (p := n))) (2 * T.nonlinearCount) := by
    apply projected
    intro i j o
    let q (u : ℝ × ℝ) := Q + u.1 • Matrix.single i.1 i.2 1
    let k (u : ℝ × ℝ) := path j u.2
    have hqC : Continuous q := continuous_const.add (continuous_fst.smul continuous_const)
    have hkC : Continuous k := continuous_const.add (continuous_snd.smul continuous_const)
    have hqT : Tendsto q (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 Q) := by simpa [q] using (hqC.continuousAt (x := ((0:ℝ),(0:ℝ)))).tendsto
    have hkT : Tendsto k (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 K) := by simpa [k, path] using (hkC.continuousAt (x := ((0:ℝ),(0:ℝ)))).tendsto
    filter_upwards [hqT.eventually (hU.mem_nhds hQ), hkT.eventually (hV.mem_nhds hK)] with u hq hk
    have he := hproject (q u) hq (k u) hk o
    simp only [mul_sub, Finset.sum_sub_distrib] at he
    change (∑ h, weight o h * parametrizedTrace P (fun ij => (q u) ij.1 ij.2) (slots j u.2) h) =
      ((q u) * (referenceKeyDifferences K + u.2 • Matrix.single j.1 j.2 (1:ℝ))) o.1 o.2 + offset j u.2 o
    rw [← referenceKeyDifferences_add_tailKeyUnit K j u.2]
    change (∑ h, weight o h * parametrizedTrace P (fun ij => (q u) ij.1 ij.2) (cache (k u)) h) =
      ((q u) * referenceKeyDifferences (k u)) o.1 o.2 + offset j u.2 o
    dsimp only [offset, weight, slots, k] at he ⊢
    linarith
  have ht : T.nonlinearCount = P.toProgram.nonlinearCount := liftCacheSlots_nonlinearCount P id
  rwa [ht] at hbound

/-- The finite rank bound also holds with all charged arithmetic gates
of the original circuit in place of its nonlinear gates. -/
theorem source_nonlinearRank_to_arithmeticRank {X I J O : Type*} {s : ℕ}
    (P : Source X s) (tensor : I × (J × O) → ℝ)
    (h : CoefficientRankAtMost tensor (2 * P.toProgram.nonlinearCount)) :
    CoefficientRankAtMost tensor (2 * P.toProgram.arithmeticCount) := by
  obtain ⟨N, terms, left, right, output, hterms, heq⟩ := h
  refine ⟨N, terms, left, right, output, hterms.trans ?_, heq⟩
  exact Nat.mul_le_mul_left 2 (program_nonlinearCount_le_arithmeticCount P.toProgram)

/-- Convert the result of rank lifting into the indexed decompositions
used by exact rectangular rank exponents. The same budget bounds the
number of scalar products after padding with zero terms. -/
theorem rectangularDecomposition_of_coefficientRankAtMost {b d n r : ℕ}
    (h : CoefficientRankAtMost
      (coefficientTensor (matrixProductPairing (K := ℝ) (m := b) (n := d) (p := n))) r) :
    Nonempty (DeltaRule.CoefficientDecomposition
      (DeltaRule.rectangularCoefficients (I := Fin b) (J := Fin d) (K := Fin n)) (Fin r)) := by
  obtain ⟨ι, terms, first, second, last, hcard, hcoeff⟩ := h
  obtain ⟨left, right, output, hterms⟩ := exists_fin_rank_terms_of_card_le terms hcard first second last
  refine ⟨⟨left, right, output, fun x y z => ?_⟩⟩
  simpa only [coefficientTensor, coefficientFlattening, matrixProductPairing_matrixUnit,
    DeltaRule.rectangularCoefficients] using (hcoeff (x, y, z)).trans (hterms x y z)

end FullKeyLift

end

end MatrixComplexity.PreprocessedAttention
