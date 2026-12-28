import MatrixComplexityLean.SeedHidden

/-! # Fixed supports on a common graph box and the finite rectangular bound -/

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

local notation "ι" => RingHom.id ℝ
variable {M N : A → ℕ} {R : Family A p d q M N}

theorem support_sum (top : Link.NoRetraction) (h : Family.Identifying R) :
    ∃ W : A → SpaceV (Zed p q), p*q ≤ ∑ i, widthOf (W i) ∧
    (∀ i, charge d (width (W i)) ≤ 2*M i) ∧
    ∃ V : Set (XY p d q → ℝ), IsOpen V ∧ V.Nonempty ∧
      ∀ u ∈ V, ∀ i, invisible (R i) u (W i) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨B,hB,hb,hx⟩ := mem_nhds_iff.mp hx
  let L := fun i => (R i).record ι
  obtain ⟨U,V,hu,⟨u,hv⟩,hV,hs,hc⟩ := common_box L hb ⟨x,hx⟩
  have hv' (v) (he : v ∈ V) : Family.Patch R v := hB (hu (hs he))
  have hh (v) (he : v ∈ V) (i : A) : ∀ᶠ z in 𝓝 v, holds (R i) z := by
    filter_upwards [hV.mem_nhds he,(hv' v he).accepts] with z hz h0
    exact ⟨(hv' z hz).valid i,h0 i⟩
  let W := fun i => total (L i) V
  have hi (v) (he : v ∈ V) (i : A) : invisible (R i) v (W i) :=
    hidden _ _ top (hc i) he (hh _ he i)
  exact ⟨W,size_hidden _ R (hv' _ hv) W (hi _ hv),fun i =>
    ((hc i).charged hv).trans (record_rank _ _ (hh _ hv i)),V,hV,⟨u,hv⟩,hi⟩

/-- Integer witness form of (27). Its charge is at least the charge
evaluated at the minimum admissible sum of outer dimensions. -/
def Directions (p d q k m : ℕ) :=
  ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a ≤ p ∧ b ≤ q ∧ p*q ≤ k*(a*b) ∧ charge d (a+b) ≤ 2*m

theorem pigeon (f : A → ℕ) (hn : 0 < n) (h : n ≤ ∑ i, f i) :
    ∃ i, n ≤ size A * f i := by
  have hne : Nonempty A := by
    by_contra! h0
    simp at h
    omega
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨i,h.trans ((Finset.sum_le_sum (s:=Finset.univ) (fun j hj => hi j hj)).trans_eq
    (by simp [size]))⟩

theorem direction_lower (top : Link.NoRetraction) (hp : 0 < p) (hq : 0 < q)
    (h : Family.Identifying R) (hm : ∀ i, M i ≤ m) : Directions p d q (size A) m := by
  obtain ⟨W,hw,hc,_⟩ := support_sum top h
  obtain ⟨i,hi⟩ := pigeon _ (Nat.mul_pos hp hq) hw
  have h1 := hi.trans (Nat.mul_le_mul_left _ (area (W i)))
  have ht := Nat.pos_of_mul_pos_left ((Nat.mul_pos hp hq).trans_le h1)
  have ha := Nat.pos_of_mul_pos_right ht
  have hb := Nat.pos_of_mul_pos_left ht
  exact ⟨_,_,ha,hb,(limits _).1,(limits _).2,h1,(hc i).trans (Nat.mul_le_mul_left 2 (hm i))⟩

theorem Directions.cost (h : Directions p d q k m) : d ≤ m := by
  obtain ⟨a,b,ha,hb,_,_,_,h⟩ := h
  have he := (charge_mono d (show 2 ≤ a+b by omega)).trans h
  rw [charge_two] at he
  omega

end Geometry

end MatrixComplexity.LimitedRandomness
