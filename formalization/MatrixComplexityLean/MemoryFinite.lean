import MatrixComplexityLean.MemoryBlock
import MatrixComplexityLean.MemoryLower

/-! # Exact finite transcendental cost and finite upper and lower bounds -/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention

open CircuitWork ArithmeticInputCode MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler
open Set

variable {n d q : ℕ}

open Functional DeltaRule

variable {M N : ℕ}

def fullBudget (N d M : ℕ) :=
  let k := deficit N M
  let u := blockSize k
  rectWork u d u + d*N + 5*N^2

theorem block_protocol (n d M : ℕ) :
    Attained n d M (fullBudget (n+1) d M) (deficit (n+1) M) := by
  let k := deficit (n+1) M
  have hk : k ≤ (n+1)*n := Nat.sub_le _ _
  obtain ⟨u,v,a,b,e,c,hu,hv,hvn,hc⟩ := cover_block hk
  obtain ⟨s,hs⟩ := stored_cost d c
  have hq : (n+1)*n - k ≤ M := by
    change (n+1)*n - ((n+1)*n-M) ≤ M
    omega
  have hb := normalize (assemble d a b e c hv hc)
  have hcost : d*v + rectWork u d u + k + (n+1)*(n+1) + (n+1) +
      (n+1)*((n+1)*2) ≤ fullBudget (n+1) d M := by
    change _ ≤ rectWork (blockSize k) d (blockSize k) + d*(n+1) + 5*(n+1)^2
    rw [← hu]
    nlinarith [Nat.mul_le_mul_left d (hvn.trans (Nat.le_succ n))]
  exact protocol_of_budgets hq hs (hb.mono hcost le_rfl) (fun _ => rfl)

theorem attaining_work (hN : 1 ≤ N) (d M : ℕ) :
    ∃ q ≤ M, ∃ P : Protocol (N-1) d q, P.work ≤ Cback N d M := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  let S := {s : ℕ | ∃ t, Attained n d M s t}
  have h : S.Nonempty := ⟨_,_,block_protocol n d M⟩
  obtain ⟨_,q,hq,P,hs,_⟩ := (csInf_mem h : ∃ t, Attained n d M (sInf S) t)
  exact ⟨q,hq,P,hs⟩

theorem block_upper (hN : 1 ≤ N) (d M : ℕ) : Cback N d M ≤ fullBudget N d M := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  exact csInf_le (s := {s : ℕ | ∃ t, Attained n d M s t}) (OrderBot.bddBelow _)
    ⟨_,block_protocol n d M⟩

theorem quadratic_floor (hN : 1 ≤ N) (hd : 0 < d) (M : ℕ) :
    N*(N-1) ≤ 2*Cback N d M := by
  obtain ⟨q,_,P,hs⟩ := attaining_work hN d M
  have h := (protocol_lower P hd).2.1.trans (Nat.mul_le_mul_left _ hs)
  rwa [Nat.sub_add_cancel hN] at h

/-- Proposition 2.4. The upper bound uses exactly the selected positions
in the block, even when the deficit is strictly smaller than its area. -/
theorem transcendental_exact (hN : 1 ≤ N) (hd : 0 < d) (M : ℕ) :
    Ctrans N d M = deficit N M := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  let S := {t : ℕ | ∃ s, Attained n d M s t}
  have hu : deficit (n+1) M ∈ S := ⟨_,block_protocol n d M⟩
  have hs : S.Nonempty := ⟨_,hu⟩
  obtain ⟨_,q,hq,P,_,ht⟩ := (csInf_mem hs : ∃ s, Attained n d M s (sInf S))
  refine le_antisymm (csInf_le (s := S) (OrderBot.bddBelow _) hu) ?_
  have h := (protocol_lower P hd).1
  change (n+1)*n - M ≤ sInf S
  omega

theorem work_projection (hN : 1 ≤ N) (hd : 0 < d) (M : ℕ) :
    ∃ W : Submodule ℝ (Output (N-1) → ℝ),
      deficit N M ≤ Module.finrank ℝ W ∧
      Nonempty (CoefficientDecomposition
        (projectedCoefficients (ProductTensor (N-1) d) W) (Fin (2 * Cback N d M))) := by
  obtain ⟨q,hq,P,hs⟩ := attaining_work hN d M
  obtain ⟨W,hw,⟨E⟩⟩ := (protocol_lower P hd).2.2
  rw [Nat.sub_add_cancel hN] at hw
  exact ⟨W,(Nat.sub_le_sub_left hq _).trans hw,⟨E.padTerms (Fin.castLEEmb (Nat.mul_le_mul_left _ hs))⟩⟩

end MatrixComplexity.MemoryRecomputationAttention
