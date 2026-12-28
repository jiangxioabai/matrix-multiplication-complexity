import MatrixComplexityLean.SeedLens

/-! # Normalizing vectors and eliminating a unit pivot -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Lens

variable {K : Type} [RCLike F] [Field K] {L : Lens F K}
variable {x y : K} {a b : F}

variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C]

theorem ratio (L : Lens F K) (x y : K) : L.Limited (x/y) ∨ L.Limited (y/x) := by
  rcases L.limit (x/y) with h|h
  · exact Or.inl h
  · rw [inv_div] at h
    exact Or.inr (Near.limited h)

theorem maximum (L : Lens F K) (f : I → K) (s : Finset I) (h : ∃ i ∈ s, f i ≠ 0) :
    ∃ i ∈ s, f i ≠ 0 ∧ ∀ j ∈ s, L.Limited (f j / f i) := by
  induction s using Finset.induction_on with
  | empty => simp at h
  | @insert i s hi ih =>
    by_cases he : ∃ j ∈ s, f j ≠ 0
    · obtain ⟨j,hj,h0,hb⟩ := ih he
      rcases L.ratio (f i) (f j) with hx|hy
      · refine ⟨j,Finset.mem_insert_of_mem hj,h0,fun k hk => ?_⟩
        rcases Finset.mem_insert.mp hk with rfl|h'
        · exact hx
        exact hb _ h'
      by_cases h1 : f i = 0
      · refine ⟨j,Finset.mem_insert_of_mem hj,h0,fun k hk => ?_⟩
        rcases Finset.mem_insert.mp hk with rfl|h'
        · rw [h1,zero_div]; exact L.small_zero.limited
        exact hb _ h'
      refine ⟨i,Finset.mem_insert_self _ _,h1,fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl|h'
      · rw [div_self h1]; exact L.near_one.limited
      rw [← div_mul_div_cancel₀ h0]
      exact (hb k h').mul hy
    push Not at he
    obtain ⟨j,hj,hj'⟩ := h
    refine ⟨j,hj,hj',fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rcases Finset.mem_insert.mp hk with rfl|hk
      · rw [div_self hj']; exact L.near_one.limited
      rw [he k hk,zero_div]; exact L.small_zero.limited
    exact (hj' (he _ hj)).elim

def shadow (L : Lens F K) (U : Submodule K (I → K)) : Submodule F (I → F) where
  carrier := {v | ∃ w ∈ U, ∀ i, L.Near (w i) (v i)}
  zero_mem' := ⟨0,U.zero_mem,fun _ => L.small_zero⟩
  add_mem' := by
    rintro _ _ ⟨w,hw,h⟩ ⟨v,hv,g⟩
    exact ⟨_,U.add_mem hw hv,fun i => (h i).add (g i)⟩
  smul_mem' := by
    rintro a _ ⟨w,hw,h⟩
    exact ⟨_,U.smul_mem (L.lift a) hw,fun i => (L.near_lift a).mul (h i)⟩

def cutAt {G : Type} [Field G] (U : Submodule G (I → G)) (i : I) :=
  U ⊓ LinearMap.ker (LinearMap.proj i)

theorem cutAt_rank {G : Type} [Field G] {U : Submodule G (I → G)}
    {i : I} {v : I → G} (hv : v ∈ U) (hi : v i = 1) :
    Module.finrank G (cutAt U i) + 1 = Module.finrank G U := by
  let f := (LinearMap.proj i : (I → G) →ₗ[G] G).comp U.subtype
  have hs : Function.Surjective f := by
    intro t
    exact ⟨⟨t • v,U.smul_mem t hv⟩,show t*v i=t by simp [hi]⟩
  have he : (LinearMap.ker f).map U.subtype = cutAt U i := by
    ext x
    constructor
    · rintro ⟨w,hw,rfl⟩; exact ⟨w.property,hw⟩
    · rintro ⟨hx,hx'⟩; exact ⟨⟨x,hx⟩,hx',rfl⟩
  have h := (Submodule.equivMapOfInjective U.subtype U.injective_subtype
    (LinearMap.ker f)).finrank_eq
  rw [he] at h
  have ht := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self,h,add_comm] at ht
  exact ht

theorem shadow_cut {U : Submodule K (I → K)} {v : I → F} {w : I → K} {i : I}
    (hw : w ∈ U) (hi : w i = 1) (hn : ∀ j, L.Near (w j) (v j)) :
    L.shadow (cutAt U i) = cutAt (L.shadow U) i := by
  apply le_antisymm
  · rintro x ⟨a,⟨ha,h0⟩,he⟩
    exact ⟨⟨_,ha,he⟩,show x i = 0 from (he i).unique
      (by rw [show a i = 0 from h0]; exact L.small_zero)⟩
  · rintro x ⟨⟨a,ha,he⟩,h0⟩
    refine ⟨a-a i • w,⟨U.sub_mem ha (U.smul_mem _ hw),?_⟩,fun j => ?_⟩
    · change a i - a i*w i = 0
      rw [hi,mul_one,sub_self]
    · simpa [show x i = 0 from h0] using (he j).sub ((he i).mul (hn j))

end Lens

end MatrixComplexity.LimitedRandomness
