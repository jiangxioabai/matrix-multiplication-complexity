import MatrixComplexityLean.PrecisionThreshold
import MatrixComplexityLean.PrecisionNear
import MatrixComplexityLean.PrecisionInterior

/-! # The explicit finite-accuracy border lower bound -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


open Hessian Oscillation
namespace Mixed


theorem choose_step (hh : h ≤ m) (hs : s ≤ (m+1)*m*h) (he : ε ≤ threshold (m+1)) :
    ∃ η : ℝ, 0 < η ∧ spanSize m h s η ≤ 1/2 ∧
      (6*((h:ℝ)+1)+5)*spanSize m h s η ≤ gap (size (m+1))/2 ∧
      16*(((m:ℝ)+1)*ε)/η^2 ≤ gap (size (m+1))/2 := by
  let M := size (m+1)
  let R : ℝ := (2:ℝ)^(2^(M^5))
  obtain ⟨hm,hn,hk,hc,hg,hS⟩ := coverage hh hs
  have hA : 32*(M:ℝ) ≤ R := by unfold R; exact_mod_cast room hm
  have hN : (m:ℝ)+1 ≤ M := by exact_mod_cast hn
  have hH : (h:ℝ) ≤ m := by exact_mod_cast hh
  have hw : (samples m h s:ℝ)+2 ≤ R := by
    unfold samples R
    exact_mod_cast grid_width_bound hm hc hS
  have hR : 2 ≤ R := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hε : ε ≤ 1/R^16 := by
    apply he.trans
    apply one_div_le_one_div_of_le (by positivity)
    unfold R
    exact_mod_cast margin hm
  have h0 : 0 < R := by linarith
  have ha' : 2*(6*((h:ℝ)+1)+5) ≤ R := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hb' : 32*((m:ℝ)+1) ≤ R := by linarith
  have he' := step_estimate hR ha' hb' (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    hε hw (add_nonneg (Nat.cast_nonneg _) zero_le_two)
  exact ⟨1/R^4,by positivity,he'⟩

open RidgePrediction

set_option maxHeartbeats 750000 in
theorem finite_lower (ar : Arcs) (kh : Khovanskii)
    (hz : Heintz) (hh : h ≤ m) (he : 0 < ε) (ht : ε ≤ threshold (m+1))
    (ha : Approximates (n:=m+1) (d:=h+1) (cube _) ε s) :
    bound (m+1) m h ≤ 12*(s+m) := by
  by_contra! hbad
  have hnaive := bound_naive (m+1) m h
  have hs : s ≤ (m+1)*m*h := by omega
  obtain ⟨π,⟨hk,l,G,hG,hf⟩,htr⟩ := capture kh he ha
  have hnz : ¬∀ b : Rows (m+1) m → ℂ,
      InZariskiClosure (Hessian.image π.2 (6*π.1)) (embed b) := by
    intro h
    exact hbad.not_ge ((bound_le (border_of_image hG ar (by rwa [hf]))).trans
      (Nat.mul_le_mul_left 12 hk))
  obtain ⟨hm,hn,hk',hc,hg,_⟩ := coverage hh hs
  have hwt (i) : (π.2 i).wt ≤ size (m+1) := by
    rw [← hf]
    exact (hG.small.out i).2.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left 8 hk) 1).trans hg)
  obtain ⟨u,w,hu,hw,_,hsep⟩ := separation hz hm hn (Nat.le_succ m |>.trans hn) hk' hc hwt hnz
  obtain ⟨η,hη,hh',h1,h2⟩ := choose_step hh hs ht
  obtain ⟨y,hy,z,hz',ht'⟩ := htr (anchor h u w) η hη (marker_ball hu hw hh')
  apply hsep z hz'
  intro i
  calc
    _ ≤ ‖((embed (marker u w) i:ℝ):ℂ) - (block y i:ℂ)‖ + ‖(block y i:ℂ)-z i‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ gap (size (m+1))/2 + gap (size (m+1))/2 := by
      refine add_le_add ?_ ((ht' i).trans h2)
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
      exact (block_near hu hw hh' hy i).trans h1
    _ = _ := by ring

end Mixed

theorem theorem_4_2 (ar : Arcs) (kh : Khovanskii)
    (hz : Heintz) (hd : 2 ≤ d) (hh : d ≤ n)
    (he : 0 < ε) (ht : ε ≤ threshold n) :
    bound n (n-1) (d-1) ≤ 14*(cost (n:=n) (d:=d) (cube _) ε+n-1) := by
  cases n with
  | zero => omega
  | succ m =>
    cases d with
    | zero => omega
    | succ h =>
      have hb := Mixed.finite_lower ar kh hz (by omega : h ≤ m) he ht (cost_spec (cube _) he.le)
      simp only [Nat.add_sub_cancel]
      omega

end MatrixComplexity.AttentionPrecision
