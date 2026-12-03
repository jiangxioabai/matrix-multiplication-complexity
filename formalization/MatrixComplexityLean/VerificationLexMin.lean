import Mathlib.Order.PiLex
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Lexicographic selection of a tilted minimum

Minimizing coordinates in order yields a single choice from the compact
fiber of minimizers. The construction uses the ordinary product topology
and does not require continuity for the lexicographic order.
-/

namespace MatrixComplexity.MatrixProductVerification

open Set

/-- Every nonempty compact set of real coordinate vectors has a
lexicographically least member. -/
theorem exists_least_lex_on_compact {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hNonempty : K.Nonempty) :
    ∃ x ∈ K, ∀ y ∈ K, toLex x ≤ toLex y := by
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := hNonempty
    refine ⟨x, hx, fun y _ => ?_⟩
    have hxy : x = y := funext fun i => Fin.elim0 i
    rw [hxy]
  | succ n ih =>
    obtain ⟨c, hc, hhead⟩ := hK.exists_isMinOn hNonempty
      (continuous_apply (0 : Fin (n + 1))).continuousOn
    let M : Set (Fin (n + 1) → ℝ) := K ∩ {x | x 0 = c 0}
    have hM : IsCompact M := hK.inter_right (isClosed_eq (continuous_apply 0) continuous_const)
    have htail : Continuous (fun x : Fin (n + 1) → ℝ => Fin.tail x) :=
      continuous_pi fun i => continuous_apply i.succ
    have hcM : c ∈ M := ⟨hc, rfl⟩
    obtain ⟨tail, ht, hleast⟩ := ih (hM.image htail) ⟨Fin.tail c, ⟨c, hcM, rfl⟩⟩
    obtain ⟨x, hx, rfl⟩ := ht
    refine ⟨x, hx.1, fun y hy => ?_⟩
    have hxhead : x 0 = c 0 := hx.2
    by_cases hxy : x 0 = y 0
    · have hyM : y ∈ M := ⟨hy, hxy.symm.trans hxhead⟩
      have ht : toLex (Fin.tail x) ≤ toLex (Fin.tail y) := hleast _ ⟨y, hyM, rfl⟩
      rcases lt_or_eq_of_le ht with hlt | heq
      · obtain ⟨i, hi, hlt⟩ := hlt
        apply le_of_lt
        refine ⟨i.succ, ?_, hlt⟩
        refine Fin.cases (fun _ => hxy) (fun j hj => ?_)
        exact hi j (Fin.succ_lt_succ_iff.mp hj)
      · have htails : Fin.tail x = Fin.tail y := congrArg ofLex heq
        have h : x = y := funext (Fin.cases hxy (congrFun htails))
        rw [h]
    · have hle : x 0 ≤ y 0 := by
        rw [hxhead]
        exact isMinOn_iff.mp hhead _ hy
      apply le_of_lt
      exact ⟨0, fun j hj => (not_lt_of_ge (Fin.zero_le j) hj).elim, lt_of_le_of_ne hle hxy⟩

/-- A continuous potential has a unique lexicographically least minimizer on
a nonempty compact output fiber. This applies to each fixed linear tilt. -/
theorem existsUnique_lex_minimizer {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hNonempty : K.Nonempty) (potential : (Fin n → ℝ) → ℝ)
    (hcont : ContinuousOn potential K) :
    ∃! z, z ∈ K ∧ IsMinOn potential K z ∧
      ∀ y ∈ K, potential y = potential z → toLex z ≤ toLex y := by
  obtain ⟨c, hc, hmin⟩ := hK.exists_isMinOn hNonempty hcont
  let M := potential ⁻¹' {potential c} ∩ K
  have hclosed : IsClosed M := by
    change IsClosed (potential ⁻¹' {potential c} ∩ K)
    rw [inter_comm]
    exact hcont.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
  have hM : IsCompact M := hK.of_isClosed_subset hclosed inter_subset_right
  have hcM : c ∈ M := ⟨rfl, hc⟩
  obtain ⟨z, hz, hlex⟩ := exists_least_lex_on_compact hM ⟨c, hcM⟩
  have hzval : potential z = potential c := hz.1
  have hzmin : IsMinOn potential K z := by
    apply isMinOn_iff.mpr
    intro y hy
    rw [hzval]
    exact isMinOn_iff.mp hmin _ hy
  have hzlex (y : Fin n → ℝ) (hy : y ∈ K) (heq : potential y = potential z) :
      toLex z ≤ toLex y := hlex y ⟨heq.trans hzval, hy⟩
  refine ⟨z, ⟨hz.2, hzmin, hzlex⟩, ?_⟩
  rintro y ⟨hy, hymin, hylex⟩
  have heq : potential y = potential z :=
    le_antisymm (isMinOn_iff.mp hymin _ hz.2) (isMinOn_iff.mp hzmin _ hy)
  exact congrArg ofLex (le_antisymm (hylex z hz.2 heq.symm) (hzlex y hy heq))

end MatrixComplexity.MatrixProductVerification
