import MatrixComplexityLean.SeedExcess
import MatrixComplexityLean.SeedProbe

/-! # Testing containment by the annihilator and adjoining a single direction -/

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

theorem separate {V W : SpaceV I} (h : ¬ V ≤ W) :
    ∃ a, a ∈ perp W ∧ a ∉ perp V := by
  obtain ⟨P,hP⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let D := W.subtype.comp P
  have hw : LinearMap.range D = W := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩; exact (P x).property
    · intro x hx
      exact ⟨x,congrArg Subtype.val (LinearMap.congr_fun hP ⟨x,hx⟩)⟩
  by_contra! hn
  apply h
  intro x hx
  rw [← hw,orth_ker]
  intro v hv
  have hp : v ∈ perp W := by
    intro w hw'
    rw [dp_comm]
    rw [← hw] at hw'
    exact (orth_ker _ _).mp hw' v hv
  rw [dp_comm]
  exact hn _ hp _ hx

theorem plus_one {V W : SpaceV I} (v : I → ℝ)
    (h : ∀ a, a ∈ perp W → a ∉ perp V → dp a v ≠ 0) : widthOf V ≤ widthOf W + 1 := by
  let G := (LinearMap.id (M:=ℝ) (R:=ℝ)).smulRight v
  have hv : V ≤ W ⊔ LinearMap.range G := by
    by_contra he
    obtain ⟨a,ha,hb⟩ := separate he
    have hu : a ∈ perp W := fun x hx => ha x (Submodule.mem_sup_left hx)
    exact h a hu hb (ha v (Submodule.mem_sup_right ⟨1,by simp [G]⟩))
  have hi := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.range G)
  have hg : linearSize G ≤ 1 := by simpa using G.finrank_range_le
  apply (Submodule.finrank_mono hv).trans
  unfold linearSize at hg
  unfold widthOf
  omega

variable {U : Set (XY p d q → ℝ)}
variable {W H : SpaceV (Zed p q)} {S T : Finset (Fin d)} {k : Fin d}
  {u v : XY p d q → ℝ} {L : MapV ℝ (XYZ p d q) I}
variable {V : Set (XY p d q → ℝ)}
variable {M : Zed p q → ℝ} {i : Fin p} {j : Fin q}
    {a : Fin p → ℝ} {b : Fin q → ℝ}


theorem nonzero_matrix (h : W ≠ ⊥) : ∃ M ∈ W, ∃ i j, M (i,j) ≠ 0 := by
  by_contra! he
  apply h
  exact bot_unique fun x hx => show x=0 from funext fun i => he x hx i.1 i.2

theorem side_pos (hm : M ∈ W) (h0 : M (i,j) ≠ 0) :
    1 ≤ widthOf (cols W) ∧ 1 ≤ widthOf (rows W) := by
  have hp : 0 < widthOf W := by
    by_contra! he
    have h : W = ⊥ := (Submodule.eq_of_le_of_finrank_le bot_le (by simpa using he)).symm
    have := enough hm h0
    rw [h,width_bot] at this
    omega
  exact ⟨Nat.pos_of_mul_pos_right (hp.trans_le (area W)),Nat.pos_of_mul_pos_left (hp.trans_le (area W))⟩

end Geometry

end MatrixComplexity.LimitedRandomness
