import MatrixComplexityLean.HigherCut

/-! # Top and bottom lengths of the constructed decompositions -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}

open DeltaRule DeltaRule.RectangularRankPowerProgram AsymptoticCosts
namespace Mixed
variable {α κ e : ℝ}

def tau (α e : ℝ) := 2+α/2+radius α e-e

theorem tau_lt (ha : 0 < α) (hu : α ≤ 1) (he : 0 < e) : tau α e < 3 := by
  have h : radius α e < α/2+e := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [radius_sq]
    nlinarith
  unfold tau
  linarith

theorem cut_rates (modes : GradedModes) (hr : PartitionLaw κ) (H : Hypothesis21)
    (ha : 0 < α) (hu : α ≤ 1) (h : Split α e) :
    ∃ r t : ℕ → ℕ, NatUpper (fun n => 2*r n) (tau α e) ∧
      NatUpper (fun n => 2*t n) (beta α e) ∧ tau α e < 3 ∧
      ∀ᶠ n in atTop, Both n (side α n) (r n) (t n) ∧ n^3 ≤ t n := by
  have he := h.1
  have he' : e < 1 := by linarith [h.2.1]
  obtain ⟨M,hm,ht⟩ := lemma_4_3 ha hu
  obtain ⟨L,hc,hl⟩ := asymptotic_crossing modes hr (half_pos ha) he (M:=M) (J:=side e)
    hm (side_growth he.le)
  let r n := count n (M n) (L n) (side e n) (splitCount e n)
  let t n := count (M n) n (L n) (side e n) (splitCount e n)
  have hL : Growth L (radius α e) := hl
  have hM : Growth M (α/2) := hm
  have hj : Growth (side e) e := side_growth he.le
  have hg := split_growth he.le he'
  have hn := Growth.nat
  have hx := radius_ge α e
  have hf := variable_work (show 0 < radius α e + 1 by linarith) (by linarith : 0 < e+α/2)
    (by linarith : 0 < 1-e+α/2) (hL.mul hn) (hj.mul hM) (hg.mul hM)
  have hs := variable_work (show 0 < radius α e + α/2 by linarith) (by linarith : 0 < e+1)
    (by linarith : 0 < 1-e+1) (hL.mul hM) (hj.mul hn) (hg.mul hn)
  rw [first_flat H (half_pos ha) (by linarith) he.le (h.small ha hu).le hx] at hf
  rw [show 1-e+1 = 2-e by ring,add_comm (radius α e),← width,← dominant,
    dominant_value H ha hu he.le h.2.1.le] at hs
  refine ⟨r,t,NatUpper.scale 2 ?_,NatUpper.scale 2 ?_,tau_lt ha hu he,?_⟩
  · exact (hf.scale 2).reduce (Eventually.of_forall fun _ => rectRank_le_work _ _ _)
  · exact (hs.scale 2).reduce (Eventually.of_forall fun _ => rectRank_le_work _ _ _)
  · filter_upwards [ht,hm.pos,hl.pos,eventually_gt_atTop 0] with n hf' hm' hl' hn'
    exact ⟨two_cuts (hc n).some hf'.some (split_ge e hn'),
      count_lower hn' (by exact_mod_cast hm') (by exact_mod_cast hl') (split_ge e hn')⟩

end Mixed

end MatrixComplexity.TensorAttention
