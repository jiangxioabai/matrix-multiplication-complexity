import MatrixComplexityLean.MemoryScoreSlices
import MatrixComplexityLean.MemoryRecovery
import MatrixComplexityLean.CircuitGradientRank

/-! # The projection theorem, the work floor and the transcendental lower bound -/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention

open CircuitWork ArithmeticInputCode MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler
open Set

variable {n d q : ℕ}

open Functional DeltaRule

variable (P : Protocol n d q)

def saveJet (k : Fin q) := P.save.program.evalJet 0 lx ry (P.save.port k)
def slotLeft : Slots n d q → XSide n d → ℝ :=
  Sum.elim (Sum.elim lx 0) (fun k => (saveJet P k).left)
def slotRight : Slots n d q → YSide n d → ℝ :=
  Sum.elim (Sum.elim ry 0) (fun k => (saveJet P k).right)
def slotMixed (i : XSide n d) (j : YSide n d) (k : Fin q) := (saveJet P k).mixed i j

theorem graph_jet (i : XSide n d) (j : YSide n d) (u : Slots n d q) :
    SliceJet (fun s t => P.graph (slice i j s t) u)
      (P.graph 0 u) (slotLeft P u i) (slotRight P u j) (Sum.elim 0 (slotMixed P i j) u) := by
  rcases u with ((a|l)|k)
  · exact SliceJet.affine 0 (lx a i) (ry a j)
  · exact SliceJet.constant 0
  · have h := P.save.program.evalJet_realizes 0 lx ry i j
      (P.save.program.hasDerivativeDataAt_of_standardRegularAt _ (P.forward 0)) (P.save.port k)
    dsimp only at h
    rw [P.save.program.evalJet_value_eq_eval] at h
    exact h

abbrev residual {H : Type} (u : H → Fin P.load.length) (i : XSide n d) (j : YSide n d) (v : H) :=
  (P.load.program.evalJet (P.graph 0) (slotLeft P) (slotRight P) (u v)).mixed i j

theorem mixed_trace {H : Type} (u : H → Fin P.load.length) (i : XSide n d) (j : YSide n d) :
    ∃ θ z, scoresTest n d θ = rectangularCoefficients i j ∧
      traceTest P u θ = residual P u i j + traceSlope P u z := by
  obtain ⟨θ,hθ⟩ := mixed_observation (slice i j)
  refine ⟨θ,slotMixed P i j,funext (fun o => hθ (diffs o) _ _ _ _ (slice_diff i j o)),?_⟩
  funext v
  let curve := fun s t => P.graph (slice i j s t)
  obtain ⟨a,l,r,h⟩ := program_mixed_realized P.load.program (P.graph 0)
    (slotLeft P) (slotRight P) (fun x i j => Sum.elim 0 (slotMixed P i j) x)
    i j curve (graph_jet P i j) (P.regular 0) (u v)
  exact (hθ (readPorts P.load.program P.graph u v) a l r _ h).trans
    (backwardProgram_mixed_eq_residual_add_slots P.load.program (P.graph 0)
      (slotLeft P) (slotRight P) (slotMixed P) i j curve (graph_jet P i j) (P.regular 0) (u v))

abbrev ProductTensor (n d : ℕ) : XSide n d → YSide n d → Output n → ℝ :=
  rectangularCoefficients

/-- Theorem 3.1 and both universal lower bounds of Proposition 2.4.
All bounds hold simultaneously for the same arbitrary protocol. -/
theorem protocol_lower (hd : 0 < d) :
    (n+1)*n ≤ P.trans + q ∧ (n+1)*n ≤ 2*P.work ∧
    ∃ W : Submodule ℝ (Output n → ℝ), (n+1)*n - q ≤ Module.finrank ℝ W ∧
      Nonempty (CoefficientDecomposition (projectedCoefficients (ProductTensor n d) W)
        (Fin (2 * P.work))) := by
  obtain ⟨u,hu⟩ := recover_trace P
  obtain ⟨D⟩ := backwardProgram_residual_decomposition P.load.program (P.graph 0)
    (slotLeft P) (slotRight P) u
  obtain ⟨hc,hw,W,hW,⟨E⟩⟩ := joint_projection (scoresTest n d) (traceTest P u)
    (traceSlope P u) (recover P) (score_surjective n hd) hu (ProductTensor n d) D (mixed_trace P u)
  simp only [Output,Row,Fintype.card_prod,Fintype.card_fin] at hc hw hW
  exact ⟨hc,hw.trans (recover_rank P),W,hW,⟨E.padTerms
    (Fin.castLEEmb (Nat.mul_le_mul_left _ (nonlinear_le P.load.program)))⟩⟩

end MatrixComplexity.MemoryRecomputationAttention
