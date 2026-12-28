import MatrixComplexityLean.SeedEveryMask

/-! # An open set of inputs with a common line or a simultaneous separating arc -/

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
open Arcs
variable {e : ℝ → Zed p q → ℝ} {v : Zed p q → K}
variable {U V : Set (XY p d q → ℝ)} {W : SpaceV (Zed p q)}

def CommonLine (S : Straight ℝ (XYZ p d q) T m) (U : Set (XY p d q → ℝ)) :=
  ∃ W, Line W ∧ ∀ x ∈ U, invisible S x W

def Inside (U V : Set (XY p d q → ℝ)) := V ⊆ U ∧ IsOpen V ∧ V.Nonempty

theorem reveal (ho : IsOpen U) (hne : U.Nonempty) (hp : ∀ x ∈ U, holds S x)
    (hn : ∀ V, Inside U V → ¬CommonLine S V)
    (W : A → SpaceV (Zed p q)) (hw : ∀ i, Line (W i)) (s : Finset A) :
    ∃ V, Inside U V ∧ ∃ y : A → Zed p q → ℝ,
      ∀ i ∈ s, y i ∈ perp (W i) ∧ ∀ x ∈ V, Live (probes S x) (y i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨U,⟨Subset.rfl,ho,hne⟩,0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨V,hv,y,hy⟩ := ih
    have he : ¬∀ x ∈ V, invisible S x (W i) := fun e => hn V hv ⟨_,hw i,e⟩
    push Not at he
    obtain ⟨u,hu,hh⟩ := he
    obtain ⟨v,hp',hl⟩ := live_near (hp u (hv.1 hu)) hh
    obtain ⟨D,hd,hdo,hdu⟩ := mem_nhds_iff.mp
      (hl.and (eventually_mem_set.mpr (hv.2.1.mem_nhds hu)))
    have hs : D ⊆ V := fun _ hx => (hd hx).2
    refine ⟨D,⟨hs.trans hv.1,hdo,u,hdu⟩,Function.update y i v,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [Function.update_self]
      exact ⟨hp',fun _ hx => (hd hx).1⟩
    rw [Function.update_of_ne (by rintro rfl; contradiction)]
    exact ⟨(hy j hj).1,fun x hx => (hy j hj).2 x (hs hx)⟩


theorem normalized_interval (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (hn : normalized S) (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) (hm : m ≤ 2*d)
    (ho : IsOpen U) (hne : U.Nonempty) (ha : ∀ x ∈ U, holds S x) :
    ∃ V, Inside U V ∧ (CommonLine S V ∨ (m = 2*d ∧ ∀ x ∈ V, room S x 2)) := by
  obtain ⟨D,hdU,hdo,hdn,hr⟩ := refine_family (records S) ho hne Finset.univ
  by_cases he : ∃ V, Inside D V ∧ CommonLine S V
  · obtain ⟨V,hv,hl⟩ := he
    exact ⟨V,⟨hv.1.trans hdU,hv.2⟩,Or.inl hl⟩
  push Not at he
  have ht : ∀ x ∈ D, holds S x := fun x hx => ha x (hdU hx)
  obtain ⟨V,hv,y,hy⟩ := reveal hdo hdn ht he
    (fun A => candidate (total (records S A) D)) (fun _ => candidate_line hp hq _) Finset.univ
  refine ⟨D,⟨hdU,hdo,hdn⟩,Or.inr ?_⟩
  exact every_mask hardy top hn hd hm (fun A => hr A (Finset.mem_univ _)) ht
    hv.1 hv.2.1 hv.2.2 y (fun A => (hy A (Finset.mem_univ _)).1)
    (fun x hx A => (hy A (Finset.mem_univ _)).2 x hx)

end Singular

end MatrixComplexity.LimitedRandomness
