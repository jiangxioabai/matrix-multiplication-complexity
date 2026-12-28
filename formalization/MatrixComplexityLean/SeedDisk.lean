import MatrixComplexityLean.SeedCurves

/-! # Euclidean balls and the disk crossing lemma -/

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

def disk (I : Type) [Fintype I] (R : ℝ) := {x : I → ℝ | dp x x ≤ R}
def rim (I : Type) [Fintype I] (R : ℝ) := {x : I → ℝ | dp x x = R}

theorem pos (x : I → ℝ) : 0 ≤ dp x x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem single (i : I) (x : I → ℝ) : x i*x i ≤ dp x x :=
  Finset.single_le_sum (f:=fun j => x j*x j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem definite (h : dp x x ≤ 0) : x = 0 := by
  funext i
  exact mul_self_eq_zero.mp (le_antisymm ((single i _).trans h) (mul_self_nonneg _))

theorem strict (h : x ≠ 0) : 0 < dp x x := lt_of_not_ge fun he => h (definite he)

theorem radius (hx : x ∈ disk I R) (i : I) : |x i| ≤ Real.sqrt R := by
  apply Real.le_sqrt_of_sq_le
  simpa [sq] using (single i _).trans hx

theorem compact (I : Type) [Fintype I] (R : ℝ) : IsCompact (disk I R) := by
  have hc : Continuous (fun x : I → ℝ => dp x x) := by unfold dp; fun_prop
  refine isCompact_Icc.of_isClosed_subset (isClosed_le hc continuous_const)
    (s:=Icc (fun _ => -Real.sqrt R) (fun _ => Real.sqrt R)) ?_
  intro x hx
  exact ⟨fun i => (abs_le.mp (radius hx i)).1,fun i => (abs_le.mp (radius hx i)).2⟩

theorem center (I : Type) [Fintype I] (hR : 0 ≤ R) : (0 : I → ℝ) ∈ disk I R := by
  simpa [disk] using hR

/-- Brouwer's no-retraction theorem in coordinates. -/
def NoRetraction : Prop :=
  ∀ {I : Type} [Fintype I] {R : ℝ}, 0 < R →
    ∀ r : (I → ℝ) → I → ℝ, ContinuousOn r (disk I R) →
    MapsTo r (disk I R) (rim I R) → EqOn r id (rim I R) → False

theorem crossing (top : NoRetraction) (hR : 0 < R) {f : (I → ℝ) → I → ℝ}
    (hf : ContinuousOn f (disk I R)) (hb : EqOn f id (rim I R)) :
    ∃ x ∈ disk I R, f x = 0 := by
  by_contra! h
  let k (x : I → ℝ) := Real.sqrt (R / dp (f x) (f x))
  have he (x) (hx : x ∈ disk I R) := strict (h x hx)
  apply top hR (fun x => k x • f x)
  · have hc : ContinuousOn (fun x => dp (f x) (f x)) (disk I R) := by
      have hd : Continuous (fun x : I → ℝ => dp x x) := by unfold dp; fun_prop
      exact hd.comp_continuousOn hf
    exact (continuousOn_const.div hc (fun x hx => (he x hx).ne')).sqrt.smul hf
  · intro x hx
    change dp (k x • f x) (k x • f x) = R
    rw [dp_scale,dp_scalar,← mul_assoc,← sq,show k x ^ 2 = R / dp (f x) (f x) from
      Real.sq_sqrt (div_nonneg hR.le (he x hx).le),div_mul_cancel₀ _ (he x hx).ne']
  · intro x hx
    change dp x x = R at hx
    have hy : f x=x := hb hx
    simp [k,hy,hx,div_self hR.ne']

end Link

end MatrixComplexity.LimitedRandomness
