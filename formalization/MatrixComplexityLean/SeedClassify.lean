import MatrixComplexityLean.SeedFixedTest

/-! # The exceptional alternative forces all gates to be active at the endpoint -/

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

open Straight
local notation "ι" => RingHom.id ℝ
variable {T : Type} [Fintype T] {S : Straight ℝ (XYZ p d q) T m}
    {u : XY p d q → ℝ} {L : Lens ℝ K} {a : K}

namespace Point
variable (r : Point S u L)
local notation "β₀" => base (jacobian (up L u))

variable [CharZero K] {U : Set (XY p d q → ℝ)}

theorem all_active (hn : normalized S) (s : Scaled L r.sys (up L u) a) (y : T → ℝ)
    (hd : 0 < d) (hu : u ∈ U)
    (h : Regular (r.forms (a • up L y)) U)
    (hh : normals (r.forms (a • up L y)) u ≠ ⊥)
    (hx : ¬Line (total (r.forms (a • up L y)) U)) :
    2*d ≤ (r.mask (a • up L y)).card := by
  let c := a • up L y
  rcases h.kind with ho|ht
  · have he := r.cost hn s y (ho _ hu)
    by_contra! hlt
    exact hx (Study_fixed ⟨h.stable,ho,hd,hu,hh,by omega⟩ (by omega))
  obtain ⟨M,hm,hg⟩ := ht _ hu
  have hf := minor_rank h hu hm hg
  have hb := r.rank hn (a • up L y)
  omega

theorem endpoint (top : Link.NoRetraction) (hn : normalized S)
    (s : Scaled L r.sys (up L u) a) (y : T → ℝ)
    (hd : 0 < d) (hm : m ≤ 2*d) (hu : u ∈ U)
    (h : Regular (r.forms (a • up L y)) U) (hp : ∀ x ∈ U, holds S x)
    (z : Zed p q → ℝ) (hz : z ∈ perp (candidate (total (r.forms (a • up L y)) U)))
    (hg : ¬L.Limited (dp (readG r.sys (a • up L y)) (up L z))) :
    m = 2*d ∧ ∀ x ∈ U, room S x 2 := by
  let c := a • up L y
  have he : z ∉ perp (normals (r.forms c) u) := fun e => hg (r.conormal s y z e)
  have hh : normals (r.forms c) u ≠ ⊥ := by
    intro h0
    apply he
    simp [h0,perp]
  have hx : ¬Line (total (r.forms c) U) := by
    intro hl
    apply he
    change z ∈ perp (candidate (total (r.forms c) U)) at hz
    rw [candidate,if_pos hl] at hz
    exact fun w hw => hz w (normal_total hu hw)
  have ha : 2*d ≤ (r.mask c).card := r.all_active hn s y hd hu h hh hx
  have hc : (r.mask c).card ≤ m := by simpa using (r.mask c).card_le_univ
  have ht : r.forms c = S.record ι := by
    have hf : r.mask c=Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp only [Finset.card_univ,Fintype.card_fin]; omega)
    rw [forms,hf,records_full]
  refine ⟨by omega,fun x hxu => ?_⟩
  have hs : ∀ᶠ v in 𝓝 x, holds S v :=
    (show ∀ᶠ v in 𝓝 x, v ∈ U from h.stable.openSet.mem_nhds hxu).mono hp
  rcases h.kind with ho|hv
  · have hr := r.cost hn s y (ho _ hu)
    have ht' : Study (r.forms c) U x :=
      ⟨h.stable,ho,hd,hxu,h.nonzero hu hh hxu,by
        rw [h.equal x hxu u hu]; change linearSize (pull (r.forms c) u) ≤ (r.mask c).card+d at hr
        exact hr.trans (by omega)⟩
    rw [ht] at ht'
    exact rank_one_endpoint S x top hs ht'
  obtain ⟨M,hM,hb⟩ := hv _ hxu
  have hr : ∀ᶠ w in 𝓝 x, linearSize (pull (r.forms c) w) ≤ linearSize (pull (r.forms c) x) :=
    h.stable.flat _ hxu
  change M ∈ normals (r.forms c) x at hM
  rw [ht] at hr hM
  exact Double.rank_two_endpoint S x hs hd hm hr hM hb

end Point

end Singular

end MatrixComplexity.LimitedRandomness
