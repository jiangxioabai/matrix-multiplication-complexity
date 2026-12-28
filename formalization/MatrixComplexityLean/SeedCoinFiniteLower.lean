import MatrixComplexityLean.SeedCoinPaths

/-! # Expected bits with a finite nonlinear execution budget -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Coin
open Deck Construction Rates Real
namespace Tape
variable {a b c t u x y z η B D E G H J K M S T U V W X Y Z : ℝ}
    {s t₀ : Finset A} {f : A → ℕ}
variable {P : Tape A p d q} {x₀ : XYZ p d q → ℝ} {u₀ : XY p d q → ℝ}


theorem Valid.short (h : P.Valid c ε) (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q)
    (hb : P.Limit P.gates (2*(d:ℝ))) (hr : 2*r < p*q)
    (hu : P.Stable u₀) (hv : P.live (graphPoint u₀) s) : Light s P.depth r ε := by
  intro t ht hc
  have hl : P.live (graphPoint u₀) t := fun i hi => hv i (ht hi)
  by_contra! hm
  obtain ⟨_,H,hH⟩ := h.family hu hl hm
  have hg (i : t) : P.gates i.val ≤ 2*d := by
    exact_mod_cast hb _ _ (hl i i.2)
  have hh := small_bound hardy top hp hd hq le_rfl hg hH
  have hf : p*q ≤ 2*t.card := by
    simpa [rateAt,size] using (target_le (by simp [rateAt] : 0 < rateAt d (2*d))).mp hh
  omega

theorem Valid.budget [Countable A] (h : P.Valid c ε)
    (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q)
    (hb : P.Limit P.gates (2*(d:ℝ))) (hr : 2*r < p*q) (hr' : 1 < r)
    (he : 0 < ε) (hc : ε < c) (hc' : c ≤ 1)
    (hm : P.Mean P.depth B) : (c-ε)*price r ε ≤ B := by
  obtain ⟨u,hu⟩ := P.generic.exists
  have ht : Tendsto (fun x : ℝ => x*price r ε) (𝓝[<] (c-ε)) (𝓝 ((c-ε)*price r ε)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _)
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,
    (Ioi_mem_nhds (sub_pos.mpr hc)) |> mem_nhdsWithin_of_mem_nhds] with δ hδ hd'
  change δ < c-ε at hδ
  change 0 < δ at hd'
  obtain ⟨s,hs,hw⟩ := h.complete _ (correct_graph u) (ε+δ) (by linarith)
  exact ((h.short hardy top hp hd hq hb hr hu hs).lower hr' he (by linarith)
    hd' (by linarith) hw.le).1.trans (hm _ _ hs)

end Tape

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
