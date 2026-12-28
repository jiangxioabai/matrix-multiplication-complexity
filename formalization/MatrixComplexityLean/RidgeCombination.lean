import MatrixComplexityLean.RidgeZariski
import MatrixComplexityLean.RidgeGates

/-! # Simultaneous detection and the cubic rank bound -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]


variable [Algebra ℂ K] [Algebra ℝ K] {P : Type} [Fintype P]
  {M : Place K} {V : Filtered P K} {D : Frame I J L K} {S : Bank I J L K}
  {t : Cube I J L ℂ} {p : L → P}

theorem Leading.combine (h : Leading M V D t p)
    (hs : ∀ i, V.Seen D S i) (s : Finset P) :
    ∃ (w : P → ℚ) (z : Cube I J L K), z ∈ S.space ∧ (∀ i ∈ s, w i ≠ 0) ∧
      ∀ e, M.At (z e) (algebraMap ℂ K (t e) * (w (p e.2.2):K)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,(S.space).zero_mem,by simp,fun _ => by simpa using M.zero⟩
  | @insert i s hi ih =>
    obtain ⟨w,z,hz,hw,he⟩ := ih
    obtain ⟨x,hx,hp,hv⟩ := hs i
    obtain ⟨a,ha⟩ := ((insert i s).image (fun j => -w j / V.wt j x)).exists_notMem
    refine ⟨fun j => w j + a * V.wt j x,z + (a:K) • (D.logCross x).abc,
      S.space.add_mem hz (S.space.smul_mem _ hp.abc),?_,?_⟩
    · intro j hj hn
      by_cases ht : V.wt j x = 0
      · rcases Finset.mem_insert.mp hj with rfl|h
        · exact hv ht
        · exact hw j h (by simpa [ht] using hn)
      apply ha
      exact Finset.mem_image.mpr ⟨j,hj,((eq_div_iff ht).mpr (eq_neg_of_add_eq_zero_right hn)).symm⟩
    · intro e
      convert (he e).add ((M.rat a).mul (h.log_residue hx e)) using 1
      push_cast; ring

theorem Leading.bound (h : Leading M V D t p) (hs : ∀ i, V.Seen D S i) :
    Border t (3*S.card) := by
  obtain ⟨w,z,hz,hw,he⟩ := h.combine hs Finset.univ
  have hr : CoefficientRankAtMost (fun e => z e * (w (p e.2.2):K)⁻¹) (3*S.card) := by
    obtain ⟨ι,s,a,b,c,hc,ht⟩ := Bank.rank hz
    refine ⟨ι,s,a,b,fun i l => c i l * (w (p l):K)⁻¹,hc,?_⟩
    intro e; dsimp only; rw [ht,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  apply residual_border (M:=M) hr
  intro e
  have hn : (w (p e.2.2):K) ≠ 0 := by exact_mod_cast hw _ (Finset.mem_univ _)
  simpa [mul_assoc,hn] using (he e).mul ((M.rat _).inv hn)

theorem Leading.output (h : Leading M V D t p) {x : K}
    (h0 : V.Ready D S x) (hx : ∀ i, x ∉ V.reg i) : Border t (3*S.card) :=
  h.bound fun i => Classical.byContradiction fun hn => hx i (h0.good i hn)

end MatrixComplexity.RidgePrediction
