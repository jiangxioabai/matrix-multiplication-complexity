import MatrixComplexityLean.SeedPencilSize

/-! # An alternating pairing with a free two-dimensional coordinate -/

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

namespace Double

variable {W : Type} [AddCommGroup W] [Module ℝ W]

variable (A B X Y : W →ₗ[ℝ] V2) (H : W →ₗ[ℝ] End2)

theorem skew_id (h : ∀ x, dp (X x) (A x)=0) (v w : W) :
    dp (X v) (A w) = -dp (X w) (A v) := by
  have he := h (v+w)
  simp only [map_add,dp_two,Pi.add_apply] at he
  have hv := h v
  have hw := h w
  simp only [dp_two] at hv hw ⊢
  linear_combination he - hv - hw

theorem skew_zero (ha : Function.Surjective A) (h : ∀ x, dp (X x) (A x)=0)
    (v) (hv : A v=0) : X v=0 := by
  apply ext_dp
  intro y
  obtain ⟨w,rfl⟩ := ha y
  rw [skew_id A X h,hv]
  simp [dp_two]

theorem skew_two (ha : Function.Surjective A) (h : ∀ x, dp (X x) (A x)=0)
    (hn : X ≠ 0) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ w, X w = duo (-(a*(A w 1))) (a*(A w 0)) := by
  obtain ⟨v,hv⟩ := ha (duo 1 0)
  obtain ⟨u,hu⟩ := ha (duo 0 1)
  have he : X v 0=0 := by simpa [hv,dp_two] using h v
  have hg : X u 1=0 := by simpa [hu,dp_two] using h u
  have hf : X u 0= -(X v 1) := by simpa [hv,hu,dp_two] using skew_id A X h u v
  have hh (w) : X w = duo (-(X v 1 * A w 1)) (X v 1 * A w 0) := by
    apply two_ext
    · simpa [dp_two,hv,he] using skew_id A X h w v
    · simpa [dp_two,hu,hg,hf] using skew_id A X h w u
  refine ⟨_,?_,hh⟩
  intro hz
  apply hn
  apply LinearMap.ext
  intro w
  rw [hh]
  apply two_ext <;> simp [hz]

theorem skew_kills (hab : ∀ x y, ∃ v, A v=x ∧ B v=y)
    (h : ∀ x, dp (X x) (A x)=0) (hn : X ≠ 0)
    (hy : ∀ x, dp (Y x) (B x)=0) (he : ∀ x, dp (X x) (Y x)=0) :
    Y = 0 := by
  obtain ⟨a,ha,hg⟩ := skew_two A X (fun x => (hab x 0).imp fun _ e => e.1) h hn
  have hh (w) (x : V2) : dp (duo (-(a*x 1)) (a*x 0)) (Y w)=0 := by
    obtain ⟨v,h1,h2⟩ := hab x 0
    have hv := skew_zero B Y (fun y => (hab 0 y).imp fun _ e => e.2) hy v h2
    have hf := skew_id Y X he v w
    simpa [hv,hg,h1,dp_two] using hf
  apply LinearMap.ext
  intro w
  apply two_ext
  · exact (mul_eq_zero.mp (by simpa [dp_two] using hh w (duo 0 1) :
      a*Y w 0=0)).resolve_left ha
  · exact (mul_eq_zero.mp (by simpa [dp_two] using hh w (duo 1 0) :
      a*Y w 1=0)).resolve_left ha

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
