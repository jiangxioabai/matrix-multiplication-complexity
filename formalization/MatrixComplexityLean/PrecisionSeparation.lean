import MatrixComplexityLean.PrecisionEstimates

/-! # A bounded marker outside a polynomial image with an explicit gap -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}

open RidgePrediction
namespace Hessian

variable {M D A T p : ℕ}

set_option maxHeartbeats 900000 in
theorem separation (hz : Heintz) (hm : 128 ≤ M)
    (hn : n ≤ M) (hr : m ≤ M) (hk : n*m ≤ M) (hc : Fintype.card (Block n m h) ≤ M)
    {f : Grid (Rows n h) (Rows m h)} (hf : ∀ i, (f i).wt ≤ M)
    (hx : ¬ ∀ B : Rows n m → ℂ, InZariskiClosure (image f p) (embed B)) :
    ∃ (u : Data (Fin n)) (w : Data (Fin m)), (∀ i, |u i| ≤ 1/2) ∧ (∀ j, |w j| ≤ 1/2) ∧
      ¬ InZariskiClosure (image f p) (fun i => ((embed (marker u w) i : ℝ) : ℂ)) ∧
      ∀ y ∈ image f p, ¬ ∀ i, ‖((embed (marker u w) i : ℝ) : ℂ) - y i‖ ≤ gap M := by
  classical
  obtain ⟨D,A,b,L,hD,hA,hb,hl,hl',hd,ha,hL⟩ := parameters hm
  obtain ⟨B,hB⟩ := not_forall.mp hx
  obtain ⟨S,z,hs,hu,hz',hc0,hc1⟩ := integer_test hz (by omega) hc hf hD hA _ hB
  have hnz : pull S z ≠ 0 := by
    intro he
    apply hc1
    rw [← pull_eval,he,map_zero]
  obtain ⟨u,w,V,hu',hw,hv,hV,hv',hne⟩ := rational_marker hn hr hk
    (pull_degree S z hc hu) hnz hb hl hl'
  let x : Block n m h → ℂ := fun q => ((embed (marker u w) q : ℝ) : ℂ)
  have hx' : test S z x ≠ 0 := by
    have h : x = embed (fun q => (marker u w q:ℂ)) := by
      funext i; unfold x embed; split <;> simp
    rw [h,← pull_eval]
    exact hne
  have hzero (y) (hy : y ∈ image f p) : test S z y = 0 := by
    obtain ⟨c,rfl⟩ := hy
    exact hc0 c
  refine ⟨u,w,hu',hw,?_,?_⟩
  · let P : MvPolynomial (Block n m h) ℂ := ∑ i : S, MvPolynomial.C (z i:ℂ) *
      feature i.val (fun j => MvPolynomial.X j)
    have he (y) : MvPolynomial.eval y P = test S z y := by simp [P,test,feature]
    intro h
    apply hx'
    rw [← he]
    exact h P fun y hy => (he y).trans (hzero y hy)
  · intro y hy hnear
    change ∀ i, ‖x i-y i‖ ≤ gap M at hnear
    have hx2 (i) : ‖x i‖ ≤ 1/2 := by
      unfold x embed
      rw [Complex.norm_real,Real.norm_eq_abs]
      split
      · exact marker_abs _ _ _
      · norm_num
    have hy' (i) : ‖y i‖ ≤ 1 := by
      rw [← sub_sub_cancel (x i) (y i)]
      exact (norm_sub_le _ _).trans (by linarith [hx2 i,hnear i,gap_half M])
    have hi (i) : ∃ v : ℤ, x i * V = v := by
      unfold x embed
      split
      · obtain ⟨v,he⟩ := hv' (i.1.1,i.2.1)
        exact ⟨v,by exact_mod_cast he⟩
      · exact ⟨0,by simp⟩
    let T := (A*2^(M*D*M))^A
    have ht : ∀ i, |z i| ≤ (↑T:ℤ) := by unfold T; simpa only [Nat.cast_pow] using hz'
    have hvar := test_variation hc hs hu ht
      (fun i => (hx2 i).trans (by norm_num : (1:ℝ)/2 ≤ 1)) hy' (gap_pos M).le hnear
    rw [hzero _ hy,sub_zero] at hvar
    have hlo := test_lower hu hv hi hx'
    have hb' : (A*T*M*D)*V^(Fintype.card (Block n m h)*D) ≤ bill M D A L := by
      unfold bill T
      gcongr
      <;> omega
    apply (not_lt_of_ge hlo)
    calc
      _ ≤ ((↑(A*T*M*D):ℝ) * gap M) * V^(Fintype.card (Block n m h)*D) := by gcongr
      _ = (↑((A*T*M*D)*V^(Fintype.card (Block n m h)*D)):ℝ)*gap M := by push_cast; ring
      _ < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hb')
        (gap_pos M).le) (bill_gap hm hd ha hL)

end Hessian

end MatrixComplexity.AttentionPrecision
