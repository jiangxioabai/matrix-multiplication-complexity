import MatrixComplexityLean.VerificationSignTrace
import MatrixComplexityLean.VerificationTiltLimit

/-!
# Tilted minimizers of the frozen trace potential

The potential and every tilt are continuous on the compact fiber where the
selected sign trace is valid. A minimizer exists on each fiber and converges
to the product graph uniformly over compact input and tilt parameters.
-/

namespace MatrixComplexity.MatrixProductVerification.AcceptingTrace

open Set

variable {X E V : Type*} [TopologicalSpace X] [PseudoMetricSpace E] [TopologicalSpace V]

/-- Every continuous tilt of the trace potential attains a minimum on the
nonempty compact output fiber. -/
theorem exists_tilted_minimizer (trace : AcceptingTrace X E) (x : X)
    {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (hregion : ∀ z ∈ K, (x, z) ∈ trace.region) (tilt : E → ℝ)
    (htilt : ContinuousOn tilt K) (t : ℝ) :
    ∃ z ∈ K, IsMinOn (fun w => trace.potential (x, w) - t * tilt w) K z := by
  have hpotential : ContinuousOn (fun z => trace.potential (x, z)) K :=
    trace.continuousOn_potential.comp (continuous_const.prodMk continuous_id).continuousOn hregion
  exact hK.exists_isMinOn hne (hpotential.sub (htilt.const_mul t))

/-- The compact domains of both the output and the tilt supply the uniform
tilt bound required for convergence. -/
theorem uniform_limit_of_tilted_potential (trace : AcceptingTrace X E)
    {U : Set X} {K : Set E} {W : Set V} (hU : IsCompact U) (hK : IsCompact K)
    (hW : IsCompact W) (hregion : U ×ˢ K ⊆ trace.region)
    (target : X → E) (htarget : Continuous target) (hKtarget : ∀ u ∈ U, target u ∈ K)
    (hgraph : ∀ u ∈ U, ∀ z ∈ K, (∀ j, trace.residual j (u, z) = 0) ↔ z = target u)
    (tilt : V → E → ℝ) (htilt : ContinuousOn (fun q : V × E => tilt q.1 q.2) (W ×ˢ K)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u ∈ U, ∀ v ∈ W, ∀ t : ℝ, 0 < t → t < δ →
        ∀ z ∈ K, IsMinOn (fun w => trace.potential (u, w) - t * tilt v w) K z →
          dist z (target u) < ε := by
  obtain ⟨a, ha⟩ := (hW.prod hK).bddBelow_image htilt
  obtain ⟨b, hb⟩ := (hW.prod hK).bddAbove_image htilt
  have hzeros (u : X) (hu : u ∈ U) (z : E) (hz : z ∈ K) :
      trace.potential (u, z) = 0 ↔ z = target u := by
    rw [trace.potential_eq_zero_iff (hregion ⟨hu, hz⟩), trace.mem_realized]
    exact ⟨fun h => (hgraph u hu z hz).mp h.2,
      fun h => ⟨hregion ⟨hu, hz⟩, (hgraph u hu z hz).mpr h⟩⟩
  apply uniform_limit_of_tilted_minima hU hK target (fun u z => trace.potential (u, z))
    tilt htarget (trace.continuousOn_potential.mono hregion)
    (fun u hu => ⟨hKtarget u hu, (hzeros u hu (target u) (hKtarget u hu)).mpr rfl⟩)
    (fun u _ z _ => trace.potential_nonneg (u, z))
    (fun u hu z hz => (hzeros u hu z hz).mp) (max (b - a) 0) (le_max_right _ _)
  intro u hu v hv z hz
  have ha' : a ≤ tilt v (target u) := ha ⟨(v, target u), ⟨hv, hKtarget u hu⟩, rfl⟩
  have hb' : tilt v z ≤ b := hb ⟨(v, z), ⟨hv, hz⟩, rfl⟩
  exact (sub_le_sub hb' ha').trans (le_max_left _ _)

/-- If the compact portion of the product graph lies in the open ball, any
sufficiently close output lies in the interior of the closed output fiber.
The tolerated error works throughout the compact input set. -/
theorem exists_uniform_interior_margin {U : Set X} (hU : IsCompact U) (hne : U.Nonempty)
    (target : X → E) (htarget : Continuous target) (center : E) (radius : ℝ)
    (hinside : ∀ u ∈ U, target u ∈ Metric.ball center radius) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ U, ∀ z : E,
      dist z (target u) < ε → z ∈ interior (Metric.closedBall center radius) := by
  have hdist : Continuous (fun u : X => dist (target u) center) := htarget.dist continuous_const
  obtain ⟨u₀, hu₀, hmax⟩ := hU.exists_isMaxOn hne hdist.continuousOn
  have h₀ : dist (target u₀) center < radius := hinside u₀ hu₀
  refine ⟨radius - dist (target u₀) center, sub_pos.mpr h₀, ?_⟩
  intro u hu z hz
  apply interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
  change dist z center < radius
  calc
    dist z center ≤ dist z (target u) + dist (target u) center := dist_triangle _ _ _
    _ ≤ dist z (target u) + dist (target u₀) center :=
      add_le_add le_rfl (isMaxOn_iff.mp hmax _ hu)
    _ < radius := lt_sub_iff_add_lt.mp hz

end MatrixComplexity.MatrixProductVerification.AcceptingTrace
