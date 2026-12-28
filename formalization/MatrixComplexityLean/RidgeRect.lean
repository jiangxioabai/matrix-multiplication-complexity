import MatrixComplexityLean.RidgeSquare

/-! # The extra factorization variables in the rectangular specialization -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

variable {r k : ℕ} [Algebra ℝ K] [Algebra ℂ K] (s : Env r k X K) (o : Fin r)

variable {m : ℕ}

def Z : Matrix (Fin r) (Fin r) K := block s false * (block s true)ᵀ + W s o

theorem lift_Z (b : Bool) (i : Fin r) (j : Fin k) (a c : Fin r) :
    liftCol s o b i j (Z s o a c) = if b then block s false a j * col s o true i c
      else col s o false i a * block s true c j := by
  rw [Z,Matrix.add_apply,Matrix.mul_apply,map_add,lift_W,add_zero,map_sum,Finset.sum_eq_single j]
  · cases b <;> simp [Derivation.leibniz,lift_block,smul_eq_mul,mul_comm]
  · intro l _ hn; simp [Derivation.leibniz,lift_block,hn]
  · simp

theorem rot_Z (b : Bool) (i j a c : Fin r) :
    rot s o b i j (Z s o a c) =
      if b then col s o false i a * col s o true j c else col s o false j a * col s o true i c := by
  simp [Z,Matrix.mul_apply,map_sum,Derivation.leibniz,rot_block,rot_W]

theorem motion_Z (i j a c : Fin r) : motion s o i j (Z s o a c) =
    col s o false i a * col s o true j c := by
  simp [Z,Matrix.mul_apply,map_sum,Derivation.leibniz,motion_block,motion_W]

theorem block_plain (u v : Fin m ↪ Fin r) (b : Bool) (a : Fin r) (l : Fin k) :
    s.V.Plain (rect s o u v) (block s b a l) := by
  refine ⟨?_,fun p => s.good p (s.cz _)⟩
  apply Cross.ext
  · funext i j
    simp only [Frame.cross,rect,Cross.zero_ab,Pi.zero_apply,lift_block]
    split_ifs <;> simp [lift_col,rot_block]
  · funext i j
    simp [Frame.cross,rect,rot_block]
  · funext i j
    simp [Frame.cross,rect,rot_block]
  · funext e
    obtain ⟨i,j,l⟩ := e
    simp only [Frame.cross,rect,Cross.zero_abc,Pi.zero_apply,third,rot_block]
    split_ifs <;> simp [motion_block]

theorem Z_plain (u v : Fin m ↪ Fin r) (a b : Fin r) :
    s.V.Plain (rect s o u v) (Z s o a b) := by
  refine ⟨?_,?_⟩
  · apply Cross.ext
    · funext i j
      simp only [Frame.cross,rect,Cross.zero_ab,Pi.zero_apply,lift_Z]
      split_ifs <;> simp [rot_Z,Derivation.leibniz,lift_col,lift_block,smul_eq_mul,mul_comm] <;> grind
    · funext i l
      simp [Frame.cross,rect,rot_Z,Derivation.leibniz,lift_col]
    · funext j l
      simp [Frame.cross,rect,rot_Z,Derivation.leibniz,lift_col]
    · funext e
      obtain ⟨i,j,l⟩ := e
      simp only [Frame.cross,rect,Cross.zero_abc,Pi.zero_apply,third,rot_Z]
      by_cases h : i.1 = l.1 <;> by_cases g : i.2 = j.1 <;>
        simp [h,g,Derivation.leibniz,lift_col,rot_col,motion_Z,u.injective.eq_iff] <;> grind
  · intro p
    rw [Z,Matrix.add_apply,Matrix.mul_apply]
    exact (s.V.reg p).add_mem (s.good p (s.core.sum_mem fun _ _ =>
      s.core.mul_mem (s.cz _) (s.cz _))) (W_good s o _ _ p)

end MatrixComplexity.RidgePrediction
