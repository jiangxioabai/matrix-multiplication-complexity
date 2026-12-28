import MatrixComplexityLean.SeedExchange

/-! # The triangular dimension charge for a fixed output support -/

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

def charge (d b : ℕ) := ∑ i ∈ Finset.range d, min b (2+i)

theorem charge_mono (d : ℕ) (h : a ≤ b) : charge d a ≤ charge d b :=
  Finset.sum_le_sum fun _ _ => min_le_min_right _ h

theorem charge_two (d : ℕ) : charge d 2 = 2*d := by
  simp [charge,min_eq_left,mul_comm]

theorem width_bot : width (⊥ : SpaceV (Zed p q)) = 0 := by
  have hc : cols (⊥ : SpaceV (Zed p q)) = ⊥ :=
    bot_unique (cols_le fun M h j => by rw [show M = 0 from h,map_zero]; exact zero_mem _)
  have hr : rows (⊥ : SpaceV (Zed p q)) = ⊥ :=
    bot_unique (rows_le fun M h i => by rw [show M = 0 from h,map_zero]; exact zero_mem _)
  simp [width,hc,hr,widthOf]
theorem narrow (h : width W < 2) : W = ⊥ := by
  have h0 : widthOf (cols W) = 0 ∨ widthOf (rows W) = 0 := by unfold width at h; omega
  refine (Submodule.eq_of_le_of_finrank_le bot_le ?_).symm
  apply (area W).trans
  rcases h0 with h|h <;> simp [h]

theorem Nested.start (c : Nested L U V) (hu : u ∈ V) :
    min (width (total L V)) (2+0) ≤ width (sectionSpace L U ∅ u) := by
  by_cases h : 2 ≤ width (sectionSpace L U ∅ u)
  · exact (min_le_right _ _).trans h
  have h0 : total L V = ⊥ := by
    apply bot_unique
    refine iSup_le fun v => ?_
    have he : width (sectionSpace L U ∅ v.val) < 2 :=
      (c.widths _ _ v.property _ hu).trans_lt (lt_of_not_ge h)
    exact (sec_mem (c.inside v.property) (S:=∅) (fun _ _ => rfl)).trans_eq (narrow he)
  simp [h0,width_bot]

theorem Nested.advance (c : Nested L U V) (hu : u ∈ V)
    (hi : S.card < d)
    (hw : min (width (total L V)) (2+S.card) ≤ width (sectionSpace L U S u)) :
    ∃ k, k ∉ S ∧
      min (width (total L V)) (2+(S.card+1)) ≤ width (sectionSpace L U (insert k S) u) := by
  by_cases h : ∀ k, k ∉ S → width (sectionSpace L U (insert k S) u) ≤
      width (sectionSpace L U S u)
  · obtain ⟨k,hk⟩ : ∃ k, k ∉ S := by
      by_contra! h0
      have : S = Finset.univ := Finset.eq_univ_of_forall h0
      simp [this] at hi
    exact ⟨k,hk,(min_le_left _ _).trans ((c.stagnant hu h).trans
      (width_mono (sec_mono (Finset.subset_insert k S))))⟩
  push Not at h
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k,hk,by omega⟩

theorem Nested.charged (c : Nested L U V) (hu : u ∈ V) :
    charge d (width (total L V)) ≤ linearSize (pull L u) := by
  have he (i : ℕ) (hi : i ≤ d) : ∃ S : Finset (Fin d), S.card = i ∧
      min (width (total L V)) (2+i) ≤ width (sectionSpace L U S u) ∧
      linearSize (cut L S u) + charge i (width (total L V)) ≤ linearSize (pull L u) := by
    induction i with
    | zero => exact ⟨∅,rfl,c.start hu,by simp [cut_empty,charge]⟩
    | succ i ih =>
      obtain ⟨S,hs,hw,hr⟩ := ih (by omega)
      obtain ⟨k,hk,h⟩ := c.advance (S:=S) hu (by omega) (by rwa [hs])
      rw [hs] at h
      refine ⟨insert k S,by rw [Finset.card_insert_of_notMem hk,hs],h,?_⟩
      have hh := removal (u:=u) hk c.flat
      unfold charge at hr ⊢
      rw [Finset.sum_range_succ]
      omega
  obtain ⟨S,_,_,hr⟩ := he d le_rfl
  exact (Nat.le_add_left _ _).trans hr

end Geometry

end MatrixComplexity.LimitedRandomness
