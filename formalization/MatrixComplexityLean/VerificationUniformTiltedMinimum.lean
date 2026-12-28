import MatrixComplexityLean.VerificationArithmeticPaths
import MatrixComplexityLean.VerificationLexMin
import MatrixComplexityLean.VerificationTiltedMinimizerRank
import MatrixComplexityLean.VerificationTiltedTrace
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Uniform stationarity of lexicographically selected tilted minima

On a smaller input ball, the product graph has a uniform positive margin inside
the compact claim set. Consequently every minimizing claim for a sufficiently
small positive tilt is interior, and the lexicographic selection satisfies the
claimed-output gradient equation uniformly over the open tilt ball.
-/

noncomputable section

namespace MatrixComplexity.MatrixProductVerification.ArithmeticPath

open AnalyticRank ReverseChain Set

variable {A L : Type*} [Fintype A] [Fintype L]

/-- The ambient arithmetic input associated with an input and a claim. -/
def inputWithClaim (q : (A → ℝ) × (L → ℝ)) : (A ⊕ L) → ℝ :=
  inputEmbed q.1 + claimEmbed q.2

theorem continuous_inputWithClaim : Continuous (inputWithClaim (A := A) (L := L)) :=
  (inputEmbed.continuous.comp continuous_fst).add (claimEmbed.continuous.comp continuous_snd)

/-- The frozen path's equality potential with a linear tilt in the claim. -/
def tiltedObjective (path : ArithmeticPath (A ⊕ L)) (x : A → ℝ) (v : L → ℝ)
    (t : ℝ) (z : L → ℝ) : ℝ :=
  path.program.equalityPotential path.equalities (inputWithClaim (x, z)) - t * dot v z

private theorem continuous_tiltPairing : Continuous (fun q : (L → ℝ) × (L → ℝ) => dot q.1 q.2) := by
  unfold dot
  exact continuous_finsetSum Finset.univ fun j _ =>
    ((continuous_apply j).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)

/-- The compact-fiber lexicographic minimizer is uniformly interior on a
smaller input ball for a fixed open ball of tilt directions. Its defining
minimality and stationarity equations hold throughout this positive strip. -/
theorem exists_uniform_stationary_lex_minimizer {l : ℕ} [DecidableEq (A ⊕ Fin l)]
    (path : ArithmeticPath (A ⊕ Fin l)) (target : (A → ℝ) → Fin l → ℝ)
    (htarget : Continuous target) {Ω : Set (A → ℝ)} {K : Set (Fin l → ℝ)}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hK : IsCompact K)
    (hregion : Ω ×ˢ K ⊆ path.region inputWithClaim)
    (hinside : ∀ x ∈ Ω, target x ∈ interior K)
    (hzero : ∀ x ∈ Ω, ∀ z ∈ K,
      path.program.equalityPotential path.equalities (inputWithClaim (x, z)) = 0 ↔ z = target x) :
    ∃ (x₀ : A → ℝ) (r τ : ℝ) (selected : (A → ℝ) → (Fin l → ℝ) → ℝ → Fin l → ℝ),
      0 < r ∧ 0 < τ ∧ Metric.closedBall x₀ r ⊆ Ω ∧
      (∀ x ∈ Ω, ∀ v t, selected x v t ∈ K ∧
        IsMinOn (path.tiltedObjective x v t) K (selected x v t) ∧
        ∀ z ∈ K, path.tiltedObjective x v t z = path.tiltedObjective x v t (selected x v t) →
          toLex (selected x v t) ≤ toLex z) ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ v ∈ Metric.ball 0 1, ∀ t : ℝ, 0 < t → t < τ →
        IsRegularTiltedMinimum path.program path.equalities K x v t (selected x v t) ∧
        (fun j => path.program.equalityGradient path.equalities
          (inputWithClaim (x, selected x v t)) (.inr j)) = t • v) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ Metric.ball x₀ r, ∀ v ∈ Metric.ball 0 1, ∀ t : ℝ, 0 < t → t < δ →
          dist (selected x v t) (target x) < ε) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx₀)
  let B := Metric.closedBall x₀ (r / 2)
  let C := Metric.closedBall (0 : Fin l → ℝ) 1
  have hB : IsCompact B := isCompact_closedBall _ _
  have hC : IsCompact C := isCompact_closedBall _ _
  have hBΩ : B ⊆ Ω := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrsub
  have hKtarget (x : A → ℝ) (hx : x ∈ Ω) : target x ∈ K := interior_subset (hinside x hx)
  have hKne : K.Nonempty := ⟨target x₀, hKtarget x₀ hx₀⟩
  let trace := path.trace inputWithClaim continuous_inputWithClaim
  have heq (x : A → ℝ) (z : Fin l → ℝ) : trace.potential (x, z) =
      path.program.equalityPotential path.equalities (inputWithClaim (x, z)) :=
    path.trace_potential inputWithClaim continuous_inputWithClaim (x, z)
  have hslice (x : A → ℝ) (hx : x ∈ Ω) : ContinuousOn (fun z => trace.potential (x, z)) K :=
    trace.continuousOn_potential.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => hregion ⟨hx, hz⟩)
  have hobjective (x : A → ℝ) (hx : x ∈ Ω) (v : Fin l → ℝ) (t : ℝ) :
      ContinuousOn (path.tiltedObjective x v t) K := by
    have hd : Continuous (fun z : Fin l → ℝ => dot v z) :=
      continuous_tiltPairing.comp (continuous_const.prodMk continuous_id)
    have hc := (hslice x hx).sub (hd.continuousOn.const_mul t)
    simpa only [tiltedObjective, heq] using! hc
  have hex (x : A → ℝ) (hx : x ∈ Ω) (v : Fin l → ℝ) (t : ℝ) :
      ∃! z, z ∈ K ∧ IsMinOn (path.tiltedObjective x v t) K z ∧
        ∀ y ∈ K, path.tiltedObjective x v t y = path.tiltedObjective x v t z → toLex z ≤ toLex y :=
    existsUnique_lex_minimizer hK hKne _ (hobjective x hx v t)
  let selected (x : A → ℝ) (v : Fin l → ℝ) (t : ℝ) : Fin l → ℝ :=
    if hx : x ∈ Ω then (hex x hx v t).exists.choose else 0
  have hselect (x : A → ℝ) (hx : x ∈ Ω) (v : Fin l → ℝ) (t : ℝ) :
      selected x v t ∈ K ∧ IsMinOn (path.tiltedObjective x v t) K (selected x v t) ∧
        ∀ y ∈ K, path.tiltedObjective x v t y = path.tiltedObjective x v t (selected x v t) →
          toLex (selected x v t) ≤ toLex y := by
    simpa only [selected, dite_eq_left hx] using (hex x hx v t).exists.choose_spec
  have hregionB : B ×ˢ K ⊆ trace.region := fun _ hxz => hregion ⟨hBΩ hxz.1, hxz.2⟩
  have hresidual (x : A → ℝ) (hx : x ∈ B) (z : Fin l → ℝ) (hz : z ∈ K) :
      (∀ j, trace.residual j (x, z) = 0) ↔ z = target x := by
    have hreg := hregionB (show (x, z) ∈ B ×ˢ K from ⟨hx, hz⟩)
    have hpot : trace.potential (x, z) = 0 ↔ z = target x := by
      rw [heq]
      exact hzero x (hBΩ hx) z hz
    have hrealized := (trace.potential_eq_zero_iff hreg).symm.trans hpot
    simpa only [AcceptingTrace.mem_realized, hreg, true_and] using hrealized
  have hlimit := trace.uniform_limit_of_tilted_potential hB hK hC hregionB target htarget
    (fun x hx => hKtarget x (hBΩ hx)) hresidual dot continuous_tiltPairing.continuousOn
  have hconverges (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Metric.ball x₀ (r / 2), ∀ v ∈ Metric.ball 0 1, ∀ t : ℝ,
        0 < t → t < δ → dist (selected x v t) (target x) < ε := by
    obtain ⟨δ, hδ, hclose⟩ := hlimit ε hε
    refine ⟨δ, hδ, fun x hx v hv t ht htδ => ?_⟩
    have hxB : x ∈ B := Metric.ball_subset_closedBall hx
    have hvC : v ∈ C := Metric.ball_subset_closedBall hv
    have h := hselect x (hBΩ hxB) v t
    apply hclose x hxB v hvC t ht htδ (selected x v t) h.1
    simpa only [heq, tiltedObjective] using! h.2.1
  have htargetSubset : target '' B ⊆ interior K := by
    rintro _ ⟨x, hx, rfl⟩
    exact hinside x (hBΩ hx)
  obtain ⟨ε, hε, hthick⟩ := (hB.image htarget).exists_thickening_subset_open isOpen_interior htargetSubset
  obtain ⟨τ, hτ, hclose⟩ := hconverges ε hε
  refine ⟨x₀, r / 2, τ, selected, half_pos hr, hτ, hBΩ, hselect, ?_, hconverges⟩
  intro x hx v hv t ht htτ
  have hxB : x ∈ B := Metric.ball_subset_closedBall hx
  have h := hselect x (hBΩ hxB) v t
  have hz : selected x v t ∈ interior K := hthick <| Metric.mem_thickening_iff.mpr
    ⟨target x, ⟨x, hxB, rfl⟩, hclose x hx v hv t ht htτ⟩
  have hreg : path.program.StandardRegularAt (inputWithClaim (x, selected x v t)) :=
    (hregion ⟨hBΩ hxB, h.1⟩).1
  refine ⟨⟨hz, hreg, h.2.1⟩, ?_⟩
  exact claimGradient_eq_smul_of_tilted_minimum path.program path.equalities x v t hz hreg h.2.1

end MatrixComplexity.MatrixProductVerification.ArithmeticPath
