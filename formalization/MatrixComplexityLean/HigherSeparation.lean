import MatrixComplexityLean.HigherCutRates

/-! # Quantitative separation from any single orientation -/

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

/-- A single budget controls both ordinary circuits, the two layers with
linear operations free, and an additional cubic allowance. -/
theorem simultaneous (modes : GradedModes) (hr : PartitionLaw κ) (H : Hypothesis21)
    (ha : 0 < α) (hu : α ≤ 1) (h : Split α e) :
    ∃ f : ℕ → ℕ, NatUpper f (beta α e) ∧ ∀ᶠ n : ℕ in atTop,
      DF (fun (x : Data (PVars n (side α n))) (_ : Unit) => scalar x) (f n) ∧
      DF (cp (n:=n) (d:=side α n)) (f n) ∧
      ∃ r t, Both n (side α n) r t ∧ 2*r+2*t+n^3 ≤ f n := by
  obtain ⟨W,hw,hc⟩ := scalar_rate modes hr ha hu h.1 (by linarith [h.2.1])
  obtain ⟨r,t,hu',ht,hτ,he⟩ := cut_rates modes hr H ha hu h
  have hb := bill_exact H ha hu h.1.le (h.small ha hu).le
  have hβ : 3 ≤ beta α e := hb ▸ le_max_left _ _
  have h₁ := hw.weaken (show _ ≤ beta α e from hb ▸ le_max_right _ _)
  have h₂ := score_rate ha hu hβ h₁
  have hn : NatUpper (fun n => n^3) (beta α e) := by
    apply ((n_upper.mul (n_upper.mul n_upper)).weaken (show _ ≤ beta α e by linarith)).reduce
    exact Eventually.of_forall fun _ => le_of_eq (by ring)
  refine ⟨_,(((h₁.add h₂).add ((hu'.weaken (hτ.le.trans hβ)).add ht)).add hn),?_⟩
  filter_upwards [hc,he] with n hc' he'
  exact ⟨hc'.mono (by omega),(scores_from_scalar hc').mono (by omega),
    r n,t n,he'.1,by omega⟩

theorem obstruction {f : ℕ → ℕ} (ha : 0 ≤ α) (s : Socket) (hf : NatUpper f (beta α e))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(gamma α-beta α e-ε) * f n ≤ groupRank s n (side α n) := by
  filter_upwards [(grouped_growth s ha).lower _ (half_pos hε),
    eventually_le_rpow_of_admissible hf (half_pos hε),eventually_gt_atTop 0] with n h₁ h₂ hn
  apply le_trans (mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg (by positivity) _))
  rw [← Real.rpow_add (by positivity : 0 < (n:ℝ)),
    show gamma α - beta α e - ε + (beta α e + ε/2) = gamma α - ε/2 by ring]
  exact h₁

theorem corollary_D11 (modes : GradedModes) (hr : PartitionLaw κ) (H : Hypothesis21)
    (ha : 2/3 < α) (hu : α ≤ 1) (h : Split α e) :
    0 < gamma α - beta α e ∧
    ∃ f : ℕ → ℕ, NatUpper f (beta α e) ∧
      (∀ᶠ n : ℕ in atTop,
        DF (fun (x : Data (PVars n (side α n))) (_ : Unit) => scalar x) (f n) ∧
        DF (cp (n:=n) (d:=side α n)) (f n) ∧
        ∃ r t, Both n (side α n) r t ∧ 2*r+2*t+n^3 ≤ f n) ∧
      ∀ (s : Socket) (ε : ℝ), 0 < ε → ∀ᶠ n : ℕ in atTop,
        (n:ℝ)^(gamma α-beta α e-ε) * f n ≤ groupRank s n (side α n) := by
  obtain ⟨f,hf,hg⟩ := simultaneous modes hr H (by linarith) hu h
  exact ⟨sub_pos.mpr (h.improvement H ha hu),f,hf,hg,
    fun s _ hε => obstruction (by linarith) s hf hε⟩

end Mixed

end MatrixComplexity.TensorAttention
