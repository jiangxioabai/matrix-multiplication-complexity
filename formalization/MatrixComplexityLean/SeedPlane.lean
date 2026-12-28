import MatrixComplexityLean.SeedChanges

/-! # One changing factor is confined to a plane -/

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

namespace Geometry
variable {U : Set (XY p d q → ℝ)}
variable {W H : SpaceV (Zed p q)} {S T : Finset (Fin d)} {k : Fin d}
  {u v : XY p d q → ℝ} {L : MapV ℝ (XYZ p d q) I}
variable {V : Set (XY p d q → ℝ)}
variable {M : Zed p q → ℝ} {i : Fin p} {j : Fin q}
    {a : Fin p → ℝ} {b : Fin q → ℝ}

theorem nonzero_change {H' : SpaceV (XY p d q)} (h : changeAt u M ∉ H') : ∃ i j, M (i,j) ≠ 0 := by
  by_contra! hz
  have he : M = 0 := funext fun t => hz t.1 t.2
  apply h
  rw [he,changeAt,map_zero]
  exact zero_mem _

namespace Study
variable (study : Study L U u)
include study

theorem boundL (hc : ¬ cols (total L U) ≤ cols (normals L u)) :
    3*d ≤ linearSize (pull L u) ∧ width (normals L u) = 2 ∧ widthOf (cols (total L U)) ≤ 2 := by
  obtain ⟨a,ha,he⟩ := separate hc
  obtain ⟨h1,h2,_⟩ := study.extraL ha he
  obtain ⟨N,hn,r,s,hn'⟩ := nonzero_matrix study.ne
  have hp := (side_pos hn hn').2
  have hs : widthOf (cols (normals L u)) + 1 ≤ 2 := by unfold width at h2; omega
  obtain ⟨x,t,ht,hv,M,hm,hx⟩ := study.formsL ha he
  obtain ⟨i,j,h0⟩ := nonzero_change hx
  refine ⟨h1,h2,(plus_one (col j M) ?_).trans hs⟩
  intro z hz hh h
  apply hx
  apply (study.extraL hz hh).2.2 _ (displaced ht hm)
  have hh' := (study.one _ hv M hm).left z x i j
  rw [h,zero_smul] at hh'
  exact (smul_eq_zero.mp hh').resolve_left h0

theorem boundR (hc : ¬ rows (total L U) ≤ rows (normals L u)) :
    3*d ≤ linearSize (pull L u) ∧ width (normals L u) = 2 ∧ widthOf (rows (total L U)) ≤ 2 := by
  obtain ⟨b,ha,he⟩ := separate hc
  obtain ⟨h1,h2,_⟩ := study.extraR ha he
  obtain ⟨N,hn,r,s,hn'⟩ := nonzero_matrix study.ne
  have hp := (side_pos hn hn').1
  have hs : widthOf (rows (normals L u)) + 1 ≤ 2 := by unfold width at h2; omega
  obtain ⟨x,t,ht,hv,M,hm,hx⟩ := study.formsR ha he
  obtain ⟨i,j,h0⟩ := nonzero_change hx
  refine ⟨h1,h2,(plus_one (row i M) ?_).trans hs⟩
  intro z hz hh h
  apply hx
  apply (study.extraR hz hh).2.2 _ (displaced ht hm)
  have hh' := (study.one _ hv M hm).right z x i j
  rw [h,zero_smul] at hh'
  exact (smul_eq_zero.mp hh').resolve_left h0

theorem line (he : linearSize (pull L u) < 3*d) : width (total L U) ≤ 2 := by
  have hl : cols (total L U) ≤ cols (normals L u) := by
    by_contra hc
    exact he.not_ge (study.boundL hc).1
  have hr : rows (total L U) ≤ rows (normals L u) := by
    by_contra hc
    exact he.not_ge (study.boundR hc).1
  refine (Nat.add_le_add (Submodule.finrank_mono hl) (Submodule.finrank_mono hr)).trans ?_
  have hh := (normal_width (study.stable.flat _ study.mem)).trans_lt he
  rw [mul_comm 3] at hh
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hh)

end Study
end Geometry

end MatrixComplexity.LimitedRandomness
