import MatrixComplexityLean.PrecisionOscillation

/-! # From two small endpoint values to a level crossing of the derivative -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


namespace Oscillation

variable {L L' : List Fn} {f g : Fn} {U : Set ℝ}

theorem cross {a b u : ℝ} (hab : a < b)
    (ha : |f a| ≤ ε) (hb : |f b| ≤ ε)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) (hc : ∀ t ∈ Icc a b, ContinuousAt g t)
    (hu : 2*ε/(b-a) < u) (hu' : u ≤ |g a|) : ∃ t ∈ Ico a b, |g t| = u := by
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f hab
    (fun t h => (hd t h).continuousAt.continuousWithinAt)
    (fun t h => (hd t (Ioo_subset_Icc_self h)).differentiableAt.differentiableWithinAt)
  have hg : |g t| ≤ u := by
    rw [← (hd t (Ioo_subset_Icc_self ht)).deriv,he,abs_div,abs_of_pos (sub_pos.mpr hab)]
    exact le_trans (div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith))
      (sub_nonneg.mpr hab.le)) hu.le
  have hcon : ContinuousOn (fun s => |g s|) (Icc a t) := fun s hs =>
    (hc s ⟨hs.1,hs.2.trans ht.2.le⟩).abs.continuousWithinAt
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc' ht.1.le hcon (show u ∈ _ from ⟨hg,hu'⟩)
  exact ⟨r,⟨hr.1,hr.2.trans_lt ht.2⟩,hr'⟩

def grid (η : ℝ) (i : Fin (r+1)) := ((i.val:ℝ)+1)*η
def endPoint (r : ℕ) (η : ℝ) := ((r:ℝ)+2)*η

theorem grid_in (he : 0 < η) (i : Fin (r+1)) : grid η i ∈ Ioo 0 (endPoint r η) := by
  unfold grid endPoint
  have hi : (i.val:ℝ) ≤ r := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  exact ⟨by positivity,mul_lt_mul_of_pos_right (by linarith) he⟩

theorem grid_disjoint (he : 0 < η) {i j : Fin (r+1)} (hij : i < j) :
    grid η i + η ≤ grid η j := by
  have h : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast show i.val+1 ≤ j.val from hij
  unfold grid
  nlinarith

def bad [Fintype I] (f : I → ℝ) (ε : ℝ) := Finset.univ.filter (fun i => ε < |f i|)

def predGrid (i : Fin (r+1)) : Fin (r+1) := ⟨i.val-1,by omega⟩

theorem line_exception (he : 0 < η) (ha : 0 < ε)
    (hd : ∀ t ∈ Ioo 0 (endPoint r η), HasDerivAt f (g t) t)
    {u : ℝ} (hu : u ∈ Ioo (2*ε/η) (2*(2*ε/η)))
    (hc : ∀ t ∈ Ioo 0 (endPoint r η), ContinuousAt g t)
    (hcount : ∀ S : Finset ℝ, (∀ t ∈ S, t ∈ Ioo 0 (endPoint r η) ∧ |g t| = u) → S.card ≤ k) :
    (bad (fun i : Fin (r+1) => g (grid η i)) (4*ε/η)).card ≤
      2*(bad (fun i : Fin (r+1) => f (grid η i)) ε).card + k + 1 := by
  classical
  let A := bad (fun i : Fin (r+1) => f (grid η i)) ε
  let B := bad (fun i : Fin (r+1) => g (grid η i)) (4*ε/η)
  let C := A ∪ A.image predGrid ∪ {Fin.last r}
  let E := B \ C
  have hex (i) (hi : i ∈ E) : ∃ t ∈ Ico (grid η i) (grid η i+η),
      t ∈ Ioo 0 (endPoint r η) ∧ |g t| = u := by
    obtain ⟨hb,hc'⟩ := Finset.mem_sdiff.mp hi
    simp only [C,Finset.mem_union,Finset.mem_singleton,not_or] at hc'
    have hi' : i.val ≠ r := fun h => hc'.2 (Fin.ext h)
    let j : Fin (r+1) := ⟨i.val+1,by omega⟩
    have hj : predGrid j = i := Fin.ext (by simp [predGrid,j])
    have h1 : j ∉ A := fun h => hc'.1.2 (Finset.mem_image.mpr ⟨_,h,hj⟩)
    have h2 : i ∉ A := hc'.1.1
    simp [A,B,bad] at hb h1 h2
    have hg : grid η j = grid η i+η := by unfold grid; simp [j]; ring
    have hsub : Icc (grid η i) (grid η j) ⊆ Ioo 0 (endPoint r η) :=
      fun t ht => ⟨(grid_in he _).1.trans_le ht.1,ht.2.trans_lt (grid_in he _).2⟩
    obtain ⟨t,ht,hu'⟩ := cross (f:=f) (g:=g) (by rw [hg]; linarith) h2 h1
      (fun t ht => hd t (hsub ht)) (fun t ht => hc t (hsub ht))
      (u:=u) (by rw [hg,add_sub_cancel_left]; exact hu.1)
      (hu.2.le.trans (by rw [← mul_div_assoc,← mul_assoc]; norm_num; exact hb.le))
    exact ⟨t,by rwa [← hg],hsub (Ico_subset_Icc_self ht),hu'⟩
  choose t ht hmem hu' using hex
  have her : E.card ≤ k := by
    let z : E → ℝ := fun i => t i.val i.property
    have hlt (i j : E) (hi : i.val < j.val) : z i < z j :=
      (ht _ i.property).2.trans_le ((grid_disjoint he hi).trans (ht _ j.property).1)
    have hinj : Function.Injective z := by
      intro i j h
      rcases lt_trichotomy i.val j.val with hi|hi|hi
      · exact False.elim ((hlt _ _ hi).ne h)
      · exact Subtype.ext hi
      · exact False.elim ((hlt _ _ hi).ne h.symm)
    have hle := hcount (Finset.univ.image z) (by
      intro t' ht'
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht'
      exact ⟨hmem _ i.property,hu' _ i.property⟩)
    simpa [Finset.card_image_of_injective _ hinj] using hle
  have h1 := Finset.card_union_le A (A.image predGrid)
  have h2 := Finset.card_union_le (A ∪ A.image predGrid) ({Fin.last r} : Finset _)
  have h3 := Finset.card_image_le (s:=A) (f:=predGrid)
  have h4 : B.card ≤ E.card + C.card := (Finset.card_le_card
    (show B ⊆ E ∪ C from fun i hi => by simp [E,hi])).trans (Finset.card_union_le _ _)
  rw [Finset.card_singleton] at h2
  change B.card ≤ 2*A.card + k + 1
  unfold C at h4
  omega

end Oscillation

end MatrixComplexity.AttentionPrecision
