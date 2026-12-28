import MatrixComplexityLean.SeedSubmersion

/-! # Price of the measurements in a square isolated slice -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

namespace Holomorphic

variable {o : Alphabet ℂ}
variable {T : Type} [Fintype T] (S : Straight ℂ (XYZ p d q) T m)
    (B : MapV ℂ I (Zed p q)) (P : MapV ℂ T I)
    (u : XY p d q → ℂ)
local notation "ι" => RingHom.id ℂ

variable [CharZero K] {C : Finset ℂ} {u : XY p d q → ℂ} {w : I → ℂ}
  (b : Coordinates o K (XY p d q) I C u w)


set_option maxHeartbeats 600000 in
include b in
theorem local_price (hs : S.vars ⊆ C) (hp : entries P ⊆ C)
    (h : Chart o S u) (ht : LocallyOnto (equation o S B P u))
    (hd : 0 < d) (hn : 0 < size I) :
    phi p d q (size I) ≤ 2*(m:ℝ) := by
  obtain ⟨e,he,hv,hh⟩ := solve S B P b h ht
  have hf (a : XY p d q → K) (z : ℂ) (hz : z ∈ C) :
      (Motion.combine b.U a) (b.L.lift z) = 0 := by
    simp [Motion.combine_apply,(b.constants z hz).1]
  let c : Slice b.L (S.system _ _ _ hv) I := {
    u := up b.L u
    e := e
    res := S.res b.L.lift b.ext.ops (translate (up b.L u) e)
    post := extendMap b.L P
    U := b.U
    tiny := he
    regular := fun i => (b.upMotion i).regular
    du := b.du
    along := fun a => Straight.along hv (fun z hz => hf a z (hs hz))
      (Compatible.combine b.compatible.2.1 a)
    fixed := fun a => extend_fixed P (fun z hz => hf a z (hp hz))
    level := by
      intro a
      have ht' : Motion.combine b.U a b.t = 0 := by simp [Motion.combine_apply,b.frozen.1]
      rw [hh,moving_scale ht',motion_zero b.uw,smul_zero]
    onto := submersion S P b hs hp e hv hh }
  simpa [size] using c.price hd hn

theorem plane_price (hardy : HardyCoordinates o) (ho : LocalOpen)
    (h : ∀ᶠ x in 𝓝 u, Chart o S x ∧ fibre o S x 0 = 0)
    (hi : single (equation o S B P u)) (hd : 0 < d) (hn : 0 < size I) :
    phi p d q (size I) ≤ 2*(m:ℝ) := by
  have hz : ∀ᶠ x in 𝓝 u, equation o S B P x 0 = 0 :=
    h.mono fun _ hx => by rw [equation,map_zero,hx.2,map_zero]
  have he := local_surjectivity (f:=equation o S B P) ho
    (equation_analytic o S B P u h.self_of_nhds.1) hz hi
  obtain ⟨U,hs,hU,hx⟩ := mem_nhds_iff.mp (h.and he)
  obtain ⟨x,hx,_,_,G,_,_,⟨b⟩⟩ := hardy (S.vars ∪ entries P) U
    (Set.univ : Set (I → ℂ)) hU ⟨u,hx⟩ isOpen_univ Set.univ_nonempty
  exact local_price S B P b Finset.subset_union_left Finset.subset_union_right
    (hs hx).1.1 (hs hx).2 hd hn

end Holomorphic

end MatrixComplexity.LimitedRandomness
