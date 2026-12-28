import MatrixComplexityLean.SeedPriceFreedom

/-! # A cheap accepting transcript is locally unconstrained at a generic graph point -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Accounting
open Deck Geometry
variable {u : XY p d q → ℝ} {b : Bill} {U : Set (XYZ p d q → ℝ)}
  {out : (XYZ p d q → ℝ) → Bill}
local notation "ι" => RingHom.id ℝ

variable {T : Type} [Fintype T] {S : Straight ℝ (XYZ p d q) T m}

theorem small_record (hm : m < d) (hs : ∀ᶠ v in 𝓝 u, holds S v) :
    linearSize (S.record ι) ≤ 2*d := by
  obtain ⟨B,hB,hb,hu⟩ := mem_nhds_iff.mp hs
  let L := S.record ι
  obtain ⟨R,V,hR,⟨x,hx⟩,_,_,hc⟩ := common_box (fun _ : Unit => L) hb ⟨u,hu⟩
  have ht := hc ()
  have hf := ht.flat x (ht.inside hx)
  have h : linearSize (Geometry.pull L x) ≤ 2*m :=
    record_rank S x (Filter.mem_of_superset (hb.mem_nhds (hR (ht.inside hx))) hB)
  have he := records_count L x
  have hz : normals L x = ⊥ := by
    by_contra hh
    obtain ⟨M,ha,i,j,h₀⟩ := nonzero_matrix hh
    have hw := (Nat.mul_le_mul_left d (enough ha h₀)).trans (normal_width hf)
    omega
  rw [hz,widthOf,finrank_bot,Nat.add_zero] at he
  change linearSize L ≤ _
  omega

theorem local_match (top : Link.NoRetraction) (L : MapV ℝ (XYZ p d q) T)
    (hl : linearSize L ≤ 2*d) :
    ∀ᵐ u : XY p d q → ℝ, ∀ U : Set (XY p d q → ℝ), U ∈ 𝓝 u →
      ∀ᶠ y in 𝓝 (graphPoint u), ∃ v ∈ U, L y = L (graphPoint v) := by
  let E := (Module.finBasis ℝ (LinearMap.range L)).equivFun
  let M := E.toLinearMap.comp L.rangeRestrict
  have h : Function.Surjective M := E.surjective.comp
    (LinearMap.range_eq_top.mp L.range_rangeRestrict)
  filter_upwards [regular (L:=M) h (by simpa [size] using hl)] with u hu U hU
  filter_upwards [onto_near top hu hU] with y hy
  obtain ⟨v,hv,he⟩ := hy
  exact ⟨v,hv,congrArg Subtype.val (E.injective he)⟩

theorem easy (top : Link.NoRetraction)
    (h : Transcript (realRules false) U b) :
    ∀ᵐ u : XY p d q → ℝ, graphPoint u ∈ U → b.gates < d →
      ∀ᶠ y in 𝓝 (graphPoint u), y ∈ U := by
  obtain ⟨_,S,hS⟩ := h.freeze real_smooth
  by_cases hl : linearSize (S.record ι) ≤ 2*d
  · filter_upwards [h.generic real_smooth,local_match top _ hl] with u hu hh h₀ _
    filter_upwards [hh {v|graphPoint v ∈ U} (hu h₀),hS.localize _ h₀] with y hy hv
    obtain ⟨v,hv',he⟩ := hy
    exact hv ((S.factors ι realOps he).trans (hS.holds _ hv'))
  filter_upwards [h.generic real_smooth] with u hu h₀ hm
  exact (hl (small_record hm ((hu h₀).mono fun _ hv =>
    ⟨hS.valid _ hv,hS.holds _ hv⟩))).elim

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
