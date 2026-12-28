import MatrixComplexityLean.HigherMatrixDiff
import MatrixComplexityLean.HigherFiberRank

/-! # Sixteen rank contributions in the polarized fourth derivative -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


namespace Flatten

open Matrix
variable {u v c : ℕ} [Fintype X]

abbrev Key (n d : ℕ) := Triple n × Fin d

def ceiling (n d : ℕ) := 2 + 2*n^3 + 6*n*d + 6*n^2*d

/- The terms where all four derivatives land on one factor cost c each.
A single Q, K or R derivative gives nd classes, a single Z derivative
gives n³ classes, and a pair avoiding Z gives n²d classes. -/
set_option maxHeartbeats 2000000 in
theorem sixteen (U : Data X → Block u c) (V : Data X → Block c v)
    (b : Data X) (Q K R : Row n d → Data X) (Z : Triple n → Data X) :
    (∑ t : Key n d, leibniz U V b
      [Q (t.1.1,t.2),K (t.1.2.1,t.2),R (t.1.2.2,t.2),Z t.1]).rank ≤ ceiling n d * c := by
  simp only [leibniz, Finset.sum_add_distrib,ceiling]
  refine le_trans (rank_combine
      (rank_combine
        (rank_combine
          (rank_combine
            (charge_right (fun t : Key n d => ()) ?_)
            (charge_right (fun t : Key n d => (t.1)) ?_))
          (rank_combine
            (charge_right (fun t : Key n d => (t.1.2.2,t.2)) ?_)
            (charge_left (fun t : Key n d => (t.1.1,t.1.2.1,t.2)) ?_)))
        (rank_combine
          (rank_combine
            (charge_right (fun t : Key n d => (t.1.2.1,t.2)) ?_)
            (charge_left (fun t : Key n d => (t.1.1,t.1.2.2,t.2)) ?_))
          (rank_combine
            (charge_right (fun t : Key n d => (t.1.2.1,t.1.2.2,t.2)) ?_)
            (charge_left (fun t : Key n d => (t.1.1,t.2)) ?_))))
      (rank_combine
        (rank_combine
          (rank_combine
            (charge_right (fun t : Key n d => (t.1.1,t.2)) ?_)
            (charge_left (fun t : Key n d => (t.1.2.1,t.1.2.2,t.2)) ?_))
          (rank_combine
            (charge_right (fun t : Key n d => (t.1.1,t.1.2.2,t.2)) ?_)
            (charge_left (fun t : Key n d => (t.1.2.1,t.2)) ?_)))
        (rank_combine
          (rank_combine
            (charge_right (fun t : Key n d => (t.1.1,t.1.2.1,t.2)) ?_)
            (charge_left (fun t : Key n d => (t.1.2.2,t.2)) ?_))
          (rank_combine
            (charge_left (fun t : Key n d => (t.1)) ?_)
            (charge_left (fun t : Key n d => ()) ?_))))) ?_
  · intro a b _; rfl
  · intro a b h; dsimp only at h ⊢; rw [h]
  · intro a b h; dsimp only at h ⊢; rw [(Prod.mk.inj h).1,(Prod.mk.inj h).2]
  · intro a b h; dsimp only at h ⊢; rw [(Prod.mk.inj h).1,(Prod.mk.inj (Prod.mk.inj h).2).1,(Prod.mk.inj (Prod.mk.inj h).2).2]
  · intro a b h; dsimp only at h ⊢; rw [(Prod.mk.inj h).1,(Prod.mk.inj h).2]
  · intro a b h; dsimp only at h ⊢; rw [(Prod.mk.inj h).1,(Prod.mk.inj (Prod.mk.inj h).2).1,(Prod.mk.inj (Prod.mk.inj h).2).2]
  · intro a b h; dsimp only at h ⊢; rw [(Prod.mk.inj h).1,(Prod.mk.inj (Prod.mk.inj h).2).1,(Prod.mk.inj (Prod.mk.inj h).2).2]
  · intro a b h; dsimp only at h ⊢; rw [(Prod.mk.inj h).1,(Prod.mk.inj h).2]
  · intro a b h; dsimp only at h ⊢; rw [(Prod.mk.inj h).1,(Prod.mk.inj h).2]
  · intro a b h; dsimp only at h ⊢; rw [(Prod.mk.inj h).1,(Prod.mk.inj (Prod.mk.inj h).2).1,(Prod.mk.inj (Prod.mk.inj h).2).2]
  · intro a b h; dsimp only at h ⊢; rw [(Prod.mk.inj h).1,(Prod.mk.inj (Prod.mk.inj h).2).1,(Prod.mk.inj (Prod.mk.inj h).2).2]
  · intro a b h; dsimp only at h ⊢; rw [(Prod.mk.inj h).1,(Prod.mk.inj h).2]
  · intro a b h; dsimp only at h ⊢; rw [(Prod.mk.inj h).1,(Prod.mk.inj (Prod.mk.inj h).2).1,(Prod.mk.inj (Prod.mk.inj h).2).2]
  · intro a b h; dsimp only at h ⊢; rw [(Prod.mk.inj h).1,(Prod.mk.inj h).2]
  · intro a b h; dsimp only at h ⊢; rw [h]
  · intro a b _; rfl
  · simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
    exact le_of_eq (by ring)

end Flatten

end MatrixComplexity.TensorAttention
