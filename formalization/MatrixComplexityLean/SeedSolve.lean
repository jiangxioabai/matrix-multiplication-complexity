import MatrixComplexityLean.SeedEquation
import MatrixComplexityLean.SeedClosest

/-! # A regular complex solution with infinitesimal error -/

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

namespace Holomorphic

variable {o : Alphabet ℂ}
variable {T : Type} [Fintype T] (S : Straight ℂ (XYZ p d q) T m)
    (B : MapV ℂ I (Zed p q)) (P : MapV ℂ T I)
    (u : XY p d q → ℂ)
local notation "ι" => RingHom.id ℂ

theorem read_translate (L : Lens ℂ K) (e : Zed p q → K) :
    ∀ᶠ t in puncture, down L t (translate (up L u) e) = translate u (down L t e) := by
  have he : ∀ᶠ t in puncture, down L t (prodVal (up L u)) = prodVal u := by
    rw [← up_prodVal]
    exact down_up _ _
  filter_upwards [he,down_up L u,down_add L (prodVal (up L u)) e] with t h h' h₀
  funext k
  cases k with
  | inl i => exact congrFun h' i
  | inr j => exact congrFun (h₀.trans (congrArg (· + down L t e) h)) j

theorem input_regular {L : Lens ℂ K} (E : Extension o L) {e : Zed p q → K}
    (h : Chart o S u) (he : Tiny L e) :
    S.valid L.lift E.ops (translate (up L u) e) := by
  have hc : Continuous (translate u : (Zed p q → ℂ) → _) := by
    apply continuous_pi
    rintro (i|i)
    · exact continuous_const
    · exact continuous_const.add (continuous_apply i)
  have ht : Tendsto (fun t => down L t e) puncture (𝓝 0) := tendsto_pi_nhds.mpr he
  have hm := (hc.tendsto 0).comp ht
  rw [translate_zero] at hm
  apply E.valid
  filter_upwards [hm.eventually h.domain,read_translate u L e]
    with t hv hg
  rw [hg]; exact hv

variable [CharZero K] {C : Finset ℂ} {u : XY p d q → ℂ} {w : I → ℂ}
  (b : Coordinates o K (XY p d q) I C u w)

theorem solve (h : Chart o S u) (hp : LocallyOnto (equation o S B P u)) :
    ∃ e : Zed p q → K, Tiny b.L e ∧
      S.valid b.L.lift b.ext.ops (translate (up b.L u) e) ∧
      extendMap b.L P (S.res b.L.lift b.ext.ops (translate (up b.L u) e)) =
        b.t • up b.L w := by
  obtain ⟨z,hz,he⟩ := pick b.choose hp (equation_expr o S B P u) w
  let v := extendMap b.L B z
  have hv : Tiny b.L v := extend_tiny _ hz
  refine ⟨v,hv,input_regular S u b.ext h hv,?_⟩
  let x := translate (up b.L u) v
  apply b.L.vec_same
  have ht : ∀ᶠ (t : ℝ) in puncture, down b.L t (b.t • up b.L w) = (t:ℂ) • w := by
    filter_upwards [b.time,down_up b.L w,eventually_all.mpr fun i => b.L.mul b.t (up b.L w i)]
      with t h hw hm
    funext i
    exact (hm i).trans (congrArg₂ (·*·) h (congrFun hw i))
  filter_upwards [he,extend_read B b.L z,read_translate u b.L v,b.ext.res S x,
    extend_read P b.L (S.res b.L.lift b.ext.ops x),ht] with t he hb hi hr hg ht'
  change down _ _ (extendMap _ _ (S.res _ _ x)) = _
  change down _ _ v = _ at hb
  change down _ _ x = _ at hi
  rw [hg,hr,hi,hb,ht']
  exact he

end Holomorphic

end MatrixComplexity.LimitedRandomness
