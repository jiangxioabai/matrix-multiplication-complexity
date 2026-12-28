import MatrixComplexityLean.SeedCriticalRead

/-! # Envelope differentiation forces the chosen stationary point into the interior -/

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

variable [CharZero K] {C : Finset ℝ} {u : X → ℝ} {w : I → ℝ}
  (b : Coordinates realOps K X I C u w)


theorem becomes_tiny {y G : I⊕J → K} {p : K}
    (hR : 0 < R) (hC : R ∈ C)
    (hc : crit (b.L.lift R) y (G - b.t • push (up b.L w) y))
    (hd : b.D p = dp G (b.D.vec y))
    (hw : ∀ j, b.W j p = dp G ((b.W j).vec y))
    (hs : b.L.Small ((p - b.t*tilt (up b.L w) y)/b.t)) :
    Tiny b.L y ∧ G = b.t • push (up b.L w) y := by
  let a := up b.L w
  let c := p - b.t * tilt a y
  have hr : b.L.lift R ≠ 0 := (map_ne_zero b.L.lift).mpr hR.ne'
  have he : Tiny b.L (left y) := by
    intro i
    have h := (b.wtMotion i).small _ hs
    have hg := value_diff hc hr ((b.constants _ hC).2 i) (hw i)
    rw [(b.W i).quot _ b.nonzero (b.frozen.2 i),hg,b.frozen.2,b.dw,basis_dp] at h
    have eq : (- (0:K) * tilt a y - b.t * left y i) / b.t = -left y i := by
      field_simp [b.nonzero]
      ring
    rw [eq] at h
    simpa using h.neg
  have ht : b.L.Small (tilt a y) := by
    have hd' := value_diff hc hr (b.fixed _) hd
    have hg := Lens.parameter (δ:=b.D) (τ:=b.t) b.time b.derivatives hs
    have hz : b.D.vec (up b.L w) = 0 := funext fun i => b.fixed _
    rw [hd',b.scale,hz,nil_dp,mul_zero,sub_zero,neg_mul,one_mul] at hg
    simpa using hg.neg
  have ha : TameVec b.L a := fun i => (b.L.near_lift _).limited
  have hv := small_vec b.L (y:=right y) (cancel_left ht (he.dot' ha))
  have hy : Tiny b.L y := by
    rintro (i|j)
    · exact he i
    · exact hv j
  have hn : dp y y ≠ b.L.lift R := by
    intro h
    have hh := hy.dot hy.tame
    rw [h] at hh
    exact hR.ne (hh.unique (b.L.near_lift R))
  exact ⟨hy,sub_eq_zero.mp (interior hc hr hn)⟩

end Link

end MatrixComplexity.LimitedRandomness
