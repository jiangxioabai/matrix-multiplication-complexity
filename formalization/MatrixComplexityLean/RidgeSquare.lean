import MatrixComplexityLean.RidgeFrames

/-! # Vanishing mixed faces for the square specialization -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

variable {r k : ℕ} [Algebra ℝ K] [Algebra ℂ K] (s : Env r k X K) (o : Fin r)

theorem square_W {u v w : Fin k ↪ Fin r} (uw : ∀ i j, u i < w j)
    (wv : ∀ i j, w i < v j) (a b : Fin r) :
    s.V.Plain (square s o u v w) (W s o a b) := by
  have h₁ (i j) := (uw i j).ne
  have h₂ (i j) := (wv i j).ne
  have h₃ (i j) := (uw i i).trans (wv i j) |>.ne
  have h₄ (i j) := (uw i j).ne'
  have h₅ (i j) := (wv i j).ne'
  have h₆ (i j) := ((uw i i).trans (wv i j)).ne'
  refine ⟨?_,W_good s o a b⟩
  apply Cross.ext
  · funext i j
    simp [Frame.cross,square,rot_W,Derivation.leibniz,rot_col,h₁,h₂,h₃,h₄,h₅,h₆]
  · funext i l
    simp only [Frame.cross,square,Cross.zero_ac,Pi.zero_apply]
    split <;> simp_all [rot_W,rot_col,Derivation.leibniz,smul_eq_mul,u.injective.eq_iff,
      mul_comm,eq_comm]
  · funext j l
    simp [Frame.cross,square,rot_W,Derivation.leibniz,rot_col,h₁,h₂,h₃,h₄,h₅,h₆]
  · funext e
    obtain ⟨i,j,l⟩ := e
    simp only [Frame.cross,square,Cross.zero_abc,Pi.zero_apply,third]
    by_cases e : i.1 = l.1 <;> by_cases f : i.2 = j.1 <;>
      simp [rot_W,motion_W,rot_col,Derivation.leibniz,smul_eq_mul,e,f,
        w.injective.eq_iff,h₁,h₂,h₃,h₄,h₅,h₆,eq_comm,mul_comm] <;> grind

namespace Filtered

variable {P : Type} {V : Filtered P K} {D : Frame I J L K} {x y : K}

theorem Plain.add (h : V.Plain D x) (g : V.Plain D y) : V.Plain D (x+y) := by
  refine ⟨?_,fun p => (V.reg p).add_mem (h.2 p) (g.2 p)⟩
  rw [D.cross_add,h.1,g.1]
  ext <;> simp

theorem Plain.neg (h : V.Plain D x) : V.Plain D (-x) := by
  refine ⟨?_,fun p => (V.reg p).neg_mem (h.2 p)⟩
  rw [← zero_sub,D.cross_sub,h.1,D.cross_zero]
  ext <;> simp

theorem Frozen.mul (h : V.Frozen D x) (g : V.Plain D y) : V.Plain D (x*y) := by
  refine ⟨?_,fun p => (V.reg p).mul_mem (h.good p) (g.2 p)⟩
  rw [D.cross_mul,h.plain.1,g.1]
  ext <;> simp [Cross.join,Cross.pair,Cross.cubic,Frame.slope,h.a,h.b,h.c]

theorem Frozen.inv (h : V.Frozen D x) (hg : ∀ p, x⁻¹ ∈ V.reg p) : V.Frozen D x⁻¹ := by
  constructor
  · exact hg
  all_goals simp [Derivation.leibniz_inv,h.a,h.b,h.c,h.f,h.g,h.h]

end Filtered

end MatrixComplexity.RidgePrediction
