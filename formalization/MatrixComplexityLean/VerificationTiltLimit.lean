import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Convergence of tilted minima in matrix product verification

The frozen accepting path gives a nonnegative potential with a unique zero
in each output fiber. This module proves uniform convergence of minimizers of
its small linear tilts on a compact subdomain of that path.
-/

namespace MatrixComplexity.MatrixProductVerification

open Set

/-- Small potential values uniformly force closeness to the zero on a compact
set of input and output pairs. -/
theorem uniform_separation_from_unique_zero
    {U E : Type*} [TopologicalSpace U] [PseudoMetricSpace E]
    {X : Set U} {K : Set E} (hX : IsCompact X) (hK : IsCompact K)
    (target : U → E) (potential : U → E → ℝ)
    (htarget : Continuous target)
    (hpotential : ContinuousOn (fun q : U × E => potential q.1 q.2) (X ×ˢ K))
    (hnonnegative : ∀ u ∈ X, ∀ z ∈ K, 0 ≤ potential u z)
    (hunique : ∀ u ∈ X, ∀ z ∈ K, potential u z = 0 → z = target u)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℝ, 0 < m ∧ ∀ u ∈ X, ∀ z ∈ K, potential u z < m →
      dist z (target u) < ε := by
  let D : Set (U × E) := (X ×ˢ K) ∩ {q | ε ≤ dist q.2 (target q.1)}
  have hD : IsCompact D :=
    (hX.prod hK).inter_right
      (isClosed_le continuous_const (continuous_snd.dist (htarget.comp continuous_fst)))
  have hpositive : ∀ w ∈ D, 0 < potential w.1 w.2 := by
    intro w hw
    have hwX : w.1 ∈ X := hw.1.1
    have hwK : w.2 ∈ K := hw.1.2
    have hwgap : ε ≤ dist w.2 (target w.1) := hw.2
    apply lt_of_not_ge
    intro h
    have he : w.2 = target w.1 :=
      hunique w.1 hwX w.2 hwK (le_antisymm h (hnonnegative w.1 hwX w.2 hwK))
    rw [he, dist_self] at hwgap
    exact (not_le_of_gt hε) hwgap
  obtain ⟨m, hm, hmin⟩ :=
    hD.exists_forall_le' (hpotential.mono inter_subset_left) hpositive
  refine ⟨m, hm, ?_⟩
  intro u hu z hz hsmall
  apply lt_of_not_ge
  intro hfar
  exact (not_lt_of_ge (hmin (u, z) ⟨⟨hu, hz⟩, hfar⟩)) hsmall

/-- Every minimizer of the tilted potential converges uniformly to the
graph on the compact input set, provided the tilt's advantage is uniformly
bounded over the allowable outputs and tilt directions. -/
theorem uniform_limit_of_tilted_minima
    {U E V : Type*} [TopologicalSpace U] [PseudoMetricSpace E]
    {X : Set U} {K : Set E} {W : Set V} (hX : IsCompact X) (hK : IsCompact K)
    (target : U → E) (potential : U → E → ℝ) (tilt : V → E → ℝ)
    (htarget : Continuous target)
    (hpotential : ContinuousOn (fun q : U × E => potential q.1 q.2) (X ×ˢ K))
    (hzero : ∀ u ∈ X, target u ∈ K ∧ potential u (target u) = 0)
    (hnonnegative : ∀ u ∈ X, ∀ z ∈ K, 0 ≤ potential u z)
    (hunique : ∀ u ∈ X, ∀ z ∈ K, potential u z = 0 → z = target u)
    (C : ℝ) (hC : 0 ≤ C)
    (htilt : ∀ u ∈ X, ∀ v ∈ W, ∀ z ∈ K, tilt v z - tilt v (target u) ≤ C) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u ∈ X, ∀ v ∈ W, ∀ t : ℝ, 0 < t → t < δ →
        ∀ z ∈ K, IsMinOn (fun w => potential u w - t * tilt v w) K z →
          dist z (target u) < ε := by
  intro ε hε
  obtain ⟨m, hm, hsep⟩ :=
    uniform_separation_from_unique_zero hX hK target potential htarget
      hpotential hnonnegative hunique ε hε
  have hden : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  refine ⟨m / (C + 1), div_pos hm hden, ?_⟩
  intro u hu v hv t ht hsmall z hz hmin
  obtain ⟨hfeasible, hval⟩ := hzero u hu
  have hcompare : potential u z - t * tilt v z ≤ potential u (target u) -
      t * tilt v (target u) := isMinOn_iff.mp hmin _ hfeasible
  rw [hval] at hcompare
  have hP : potential u z ≤ t * (tilt v z - tilt v (target u)) := by
    calc
      potential u z ≤ (0 - t * tilt v (target u)) + t * tilt v z :=
        sub_le_iff_le_add.mp hcompare
      _ = t * (tilt v z - tilt v (target u)) := by rw [zero_sub, neg_add_eq_sub, mul_sub]
  apply hsep u hu z hz
  calc
    potential u z ≤ t * (tilt v z - tilt v (target u)) := hP
    _ ≤ t * C := mul_le_mul_of_nonneg_left (htilt u hu v hv z hz) ht.le
    _ ≤ t * (C + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le
    _ < m := (lt_div_iff₀ hden).mp hsmall

end MatrixComplexity.MatrixProductVerification
