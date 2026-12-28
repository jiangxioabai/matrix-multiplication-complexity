import MatrixComplexityLean.TopSheet

/-! # A tilted interior minimum on a component of an open path -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


open ReverseChain

theorem closed_energy (P : ArithmeticPath X) (o : Y → Return P.registers)
    (v : Data Y) (M : ℝ) : IsClosed {x ∈ Sheet P o v | barrier P x ≤ M} := by
  let W := {x ∈ Sheet P o v | barrier P x ≤ M}
  apply isClosed_of_closure_subset
  intro x hx
  letI := mem_closure_iff_nhdsWithin_neBot.mp (show x ∈ closure W from hx)
  have h : ∀ᶠ y in 𝓝[W] x, y ∈ W := self_mem_nhdsWithin
  have hs := safe_limit (M := M) P (tendsto_id.mono_left nhdsWithin_le_nhds)
    (h.mono fun _ hy => ⟨sheet_safe hy.1,hy.2⟩)
  exact ⟨sheet_on_closure _ _ _ hs (closure_mono (fun _ hy => hy.1) hx),
    le_of_tendsto (barrier_cont P hs |>.tendsto.mono_left nhdsWithin_le_nhds)
      (h.mono fun _ hy => hy.2)⟩

theorem sheet_minimum {P : ArithmeticPath X} {o : Y → Return P.registers} {v : Data Y}
    (f : Data L → Data X) (hf : Continuous f) (a : Data L)
    (ha : f a ∈ Sheet P o v) (R : ℝ) (hr : 0 < R)
    (hout : ∀ z ∈ Metric.closedBall a (2*R), f z ∈ Sheet P o v → dist z a ≤ R)
    (w : Data L) :
    ∃ z, dist z a ≤ R ∧ Safe P (f z) ∧
      IsLocalMin (fun y => barrier P (f y) - ReverseChain.dot w y) z := by
  let B := Metric.closedBall a (2*R)
  have hB : IsCompact B := isCompact_closedBall _ _
  have haB : a ∈ B := Metric.mem_closedBall_self (by positivity)
  have hw : Continuous (ReverseChain.dot w) := by unfold ReverseChain.dot; fun_prop
  obtain ⟨b,_,hb⟩ := hB.exists_isMaxOn ⟨_,haB⟩ hw.continuousOn
  let obj (y) := barrier P (f y) - ReverseChain.dot w y
  let M := obj a + ReverseChain.dot w b + 1
  let K := B ∩ f ⁻¹' {x ∈ Sheet P o v | barrier P x ≤ M}
  have hK : IsCompact K := hB.inter_right ((closed_energy P o v M).preimage hf)
  have hlt (y : Data L) (hy : y ∈ B) (hya : obj y ≤ obj a) : barrier P (f y) < M := by
    have hwy : ReverseChain.dot w y ≤ ReverseChain.dot w b := hb hy
    unfold M
    unfold obj at hya ⊢
    linarith
  have hak : a ∈ K := ⟨haB,ha,(hlt _ haB le_rfl).le⟩
  have hc : ContinuousOn obj K := by
    intro z hz
    exact (((barrier_cont P (sheet_safe hz.2.1)).comp hf.continuousAt).sub
      hw.continuousAt).continuousWithinAt
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn ⟨a,hak⟩ hc
  have hd := hout z hz.1 hz.2.1
  have hs := sheet_safe hz.2.1
  refine ⟨z,hd,hs,hmin.isLocalMin ?_⟩
  have hn : B ∈ 𝓝 z := Metric.closedBall_mem_nhds_of_mem
    (Metric.mem_ball.mpr (hd.trans_lt (by linarith)))
  apply inter_mem hn
  apply hf.continuousAt.preimage_mem_nhds
  exact inter_mem (isOpen_interior.mem_nhds hz.2.1)
    ((barrier_cont P hs).preimage_mem_nhds (ge_mem_nhds (hlt _ hz.1 (hmin hak))))

end MatrixComplexity.BatchedTop1
