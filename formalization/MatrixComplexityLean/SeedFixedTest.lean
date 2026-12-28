import MatrixComplexityLean.SeedRegularBox

/-! # A single prescribed rank-one observation on each thin patch -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

namespace Singular

open Geometry

def Line (W : SpaceV (Zed p q)) :=
  ∃ M, M ≠ 0 ∧ rankOne M ∧ W ≤ Submodule.span ℝ {M}

def candidate (W : SpaceV (Zed p q)) := if Line W then W else ⊥

theorem candidate_line (hp : 0 < p) (hq : 0 < q) (W : SpaceV (Zed p q)) : Line (candidate W) := by
  unfold candidate
  split
  · exact ‹_›
  refine ⟨fun _ => 1,?_,fun _ _ _ _ => rfl,bot_le⟩
  intro he
  exact one_ne_zero (congrFun he (⟨0,hp⟩,⟨0,hq⟩))

theorem thin_area {W : SpaceV (Zed p q)} (h : width W ≤ 2) : widthOf W ≤ 1 := by
  refine (area W).trans ?_
  unfold width at h
  generalize widthOf (cols W) = a at *
  generalize widthOf (rows W) = b at *
  have ha : a ≤ 2 := by omega
  interval_cases a <;> omega

variable {L : MapV ℝ (XYZ p d q) I} {U V : Set (XY p d q → ℝ)} {u : XY p d q → ℝ}

theorem Study_fixed (h : Study L U u) (hr : linearSize (pull L u) < 3*d) :
    Line (total L U) := by
  obtain ⟨M,hm,i,j,hg⟩ := nonzero_matrix h.ne
  have hn : M ≠ 0 := fun e => hg (congrFun e (i,j))
  refine ⟨M,hn,h.one _ h.mem _ hm,?_⟩
  have he : Submodule.span ℝ {M} ≤ total L U :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (normal_total h.mem hm))
  apply le_of_eq
  symm
  apply Submodule.eq_of_le_of_finrank_le he
  rw [finrank_span_singleton hn]
  exact thin_area (h.line hr)

theorem Regular.nonzero (h : Regular L U) (hu : u ∈ U) (hn : normals L u ≠ ⊥)
    {x} (hx : x ∈ U) : normals L x ≠ ⊥ := by
  intro he
  have hh := records_count L x
  rw [he,widthOf,finrank_bot,add_zero,h.equal x hx u hu] at hh
  have hf := records_count L u
  apply hn
  symm
  apply Submodule.eq_of_le_of_finrank_le (bot_le : (⊥ : SpaceV (Zed p q)) ≤ normals L u)
  rw [finrank_bot]
  change widthOf (normals L u) ≤ _
  omega

theorem minor_rank (h : Regular L U) (hu : u ∈ U) {M}
    (hm : M ∈ normals L u) (hn : ¬rankOne M) : 4*d ≤ linearSize (pull L u) := by
  obtain ⟨E,F,he⟩ := Double.normalize hn
  have hi := Double.free_blocks (h.stable.flat _ hu) hm he
  rw [← Double.compact_size L u E F hi]
  apply size_ker
  intro w hw
  rw [Double.compacted,LinearMap.comp_apply,hw,map_zero]

end Singular

end MatrixComplexity.LimitedRandomness
