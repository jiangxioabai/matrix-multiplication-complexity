import MatrixComplexityLean.PrecisionDictionary

/-! # Uniform rank of arbitrary differential families -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}

open RidgePrediction
namespace Hessian

variable [Field K] [CharZero K] {B : Type} {G : Graph I J n}

theorem Legal.record (h : Legal G s) (D : B → Derivation ℚ K K) (c : ℕ → K) :
    ∃ S : Bank B I J K, S.card ≤ 4*s ∧ Recorded S D c G := by
  classical
  induction h with
  | nil =>
    refine ⟨∅,by simp,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
    convert (Bank.space (∅ : Bank B I J K)).zero_mem using 1
    funext e
    exact map_zero (D e.1)
  | load _ l r ih =>
    obtain ⟨S,hs,hS⟩ := ih
    refine ⟨S,hs,?_,?_,hS.mixed⟩
    · intro a
      refine Fin.cases ?_ (fun k => hS.row k) a
      intro y
      convert (Bank.space S).zero_mem using 1
      funext e
      simp [Graph.load,bit]; split <;> simp [Formula.ev]
    · intro a
      refine Fin.cases ?_ (fun k => hS.col k) a
      intro y
      convert (Bank.space S).zero_mem using 1
      funext e
      simp [Graph.load,bit]; split <;> simp [Formula.ev]
  | @step n s G _ a b ih =>
    obtain ⟨S,hs,hS⟩ := ih
    let U : Bank B I J K :=
      {joint D c (6*s) (G.left a) (G.right a),joint D c (6*s+1) (G.left b) (G.right b),
       joint D c 0 (G.left a) (G.right b),joint D c 0 (G.left b) (G.right a)}
    have hu : U.card ≤ 4 := by
      unfold U
      apply (Finset.card_insert_le _ _).trans
      apply Nat.succ_le_succ
      apply (Finset.card_insert_le _ _).trans
      apply Nat.succ_le_succ
      exact (Finset.card_insert_le _ _).trans (by simp)
    refine ⟨S ∪ U,(Finset.card_union_le _ _).trans (by omega),?_⟩
    apply (hS.mono (Finset.subset_union_left (s₂:=U))).step
    all_goals simp [U]

theorem derivative_rank (h : Legal G s) (D : B → Derivation ℚ K K) (c : ℕ → K) :
    CoefficientRankAtMost (derivs D c G.out) (12*s) := by
  obtain ⟨S,hs,hS⟩ := h.record D c
  obtain ⟨A,T,u,v,w,ht,hv⟩ := Bank.rank hS.mixed
  exact ⟨A,T,u,v,w,by omega,hv⟩

end Hessian

end MatrixComplexity.AttentionPrecision
