import MatrixComplexityLean.SeedCritical
import MatrixComplexityLean.SeedChoice

/-! # Transport of the constrained stationarity equations -/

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

namespace Link

variable {R b c t : ℝ} {x y z g : I → ℝ}

variable [CharZero K] (L : Lens ℝ K)

theorem read_half (y : I → K) : ∀ᶠ r in puncture,
    L.read r (halfSquare y) = halfSquare (down L r y) := by
  have he : ∀ᶠ r in puncture, L.read r 2 = 2 := by simpa [map_ofNat] using L.const 2
  filter_upwards [he,L.mul (dp y y) (2:K)⁻¹,L.inv 2,down_dp L y y] with r h ha hb hc
  simp only [halfSquare,div_eq_mul_inv,ha,hb,h,hc]

theorem read_tilt (w : I → K) (y : I⊕J → K) : ∀ᶠ r in puncture,
    L.read r (tilt w y) = tilt (down L r w) (down L r y) := by
  filter_upwards [read_half L (right y),down_dp L w (left y),
    L.add (dp w (left y)) (halfSquare (right y))] with r h ha hb
  exact hb.trans (congrArg₂ (·+·) ha h)

theorem read_loss (w : I → K) (t C : K) (y : I⊕J → K) :
    ∀ᶠ r in puncture, L.read r ((C - t * tilt w y)/t) =
      (L.read r C - L.read r t * tilt (down L r w) (down L r y)) / L.read r t := by
  filter_upwards [L.mul (C-t*tilt w y) t⁻¹,L.inv t,L.sub C (t*tilt w y),
    L.mul t (tilt w y),read_tilt L w y] with r h ha hb hc hd
  simp only [div_eq_mul_inv,h,ha,hb,hc,hd]

theorem read_grad (w : I → K) (t : K) (y G : I⊕J → K) :
    ∀ᶠ r in puncture, down L r (G - t • push w y) =
      down L r G - L.read r t • push (down L r w) (down L r y) := by
  filter_upwards [eventually_all.mpr fun i => L.sub (G i) (t*push w y i),
    eventually_all.mpr fun i => L.mul t (push w y i)] with r h he
  funext i
  exact (h i).trans (by rw [he]; cases i <;> rfl)

theorem crit_back {y G : I → K}
    (hc : ∀ᶠ t in puncture, crit R (down L t y) (down L t G)) :
    crit (L.lift R) y G := by
  intro i
  apply L.same
  filter_upwards [hc,L.mul (L.lift R) (G i),L.mul (dp y G) (y i),L.const R,
    down_dp L y G] with t h he hf hr hd
  rw [he,hf,hr,hd]
  exact h i

theorem small_vec {y : I → K} (h : L.Small (halfSquare y)) : Tiny L y := by
  have ht : L.Near 2 2 := by simpa [map_ofNat] using L.near_lift 2
  have he : L.Small (dp y y) := by
    simpa only [halfSquare,div_mul_cancel₀ _ (two_ne_zero : (2:K) ≠ 0)] using h.times ht.limited
  have hs : Tendsto (fun t => Real.sqrt (dp (down L t y) (down L t y))) puncture (𝓝 0) := by
    have hu := (show Tendsto _ _ _ from he).congr' (down_dp L y y)
    simpa using hu.sqrt
  intro i
  have hb (t : ℝ) := abs_le.mp (radius (x:=down L t y) (R:=dp (down L t y) (down L t y))
    (by simp [disk]) i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hs.neg) hs
    (fun t => (hb t).1) (fun t => (hb t).2)

end Link

end MatrixComplexity.LimitedRandomness
