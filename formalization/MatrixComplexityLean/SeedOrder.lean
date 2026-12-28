import MatrixComplexityLean.SeedContact

/-! # Orders on a positive half-line and uniform estimates in a shrinking strip -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Arcs
open Asymptotics
variable [Fintype I] [Fintype J]

def BoundedBy (k : ℕ) (F : ℝ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in puncture, |F t| ≤ C * t^k

def Uniform (a b k : ℕ) (f : Plane → ℝ) :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ t in puncture, ∀ s : ℝ, |s| ≤ R*t^a → |f (t^b,s)| ≤ C*t^k

variable {N : ℕ} {P : Series} {f g : Plane → ℝ} {F G : ℝ → ℝ}

theorem eventually_between : ∀ᶠ t in puncture, 0 < t ∧ t ≤ (1:ℝ) := by
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (show (0:ℝ)<1 from zero_lt_one) :
    Iio (1:ℝ) ∈ 𝓝 (0:ℝ)) |> mem_nhdsWithin_of_mem_nhds] with t ht he
  exact ⟨ht,le_of_lt he⟩

theorem pow_start (hb : 0 < b) : Tendsto (fun t : ℝ => t^b) puncture puncture := by
  have ht : Tendsto (fun t : ℝ => t^b) puncture (𝓝 0) := by
    simpa [hb.ne'] using ((show Tendsto (fun t : ℝ => t) puncture (𝓝 0) from nhdsWithin_le_nhds).pow b)
  exact tendsto_nhdsWithin_iff.mpr ⟨ht,eventually_between.mono fun _ h => pow_pos h.1 _⟩

theorem BoundedBy.reparam (h : BoundedBy k F) (hb : 0 < b) :
    BoundedBy (b*k) (fun t => F (t^b)) := by
  obtain ⟨C,hc,he⟩ := h
  refine ⟨C,hc,?_⟩
  filter_upwards [(pow_start hb).eventually he] with t ht
  rwa [pow_mul]

theorem BoundedBy.add (h : BoundedBy k F) (g : BoundedBy k G) :
    BoundedBy k (fun t => F t + G t) := by
  obtain ⟨A,ha,he⟩ := h
  obtain ⟨B,hb,hf⟩ := g
  refine ⟨A+B,add_nonneg ha hb,?_⟩
  filter_upwards [he,hf] with t ht hu
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add ht hu)

theorem BoundedBy.neg (h : BoundedBy k F) : BoundedBy k (fun t => -F t) := by
  simpa [BoundedBy] using h

theorem BoundedBy.sub (h : BoundedBy k F) (g : BoundedBy k G) :
    BoundedBy k (fun t => F t-G t) := by simpa [sub_eq_add_neg] using h.add g.neg

theorem BoundedBy.lower (h : BoundedBy k F) (hl : l < k) :
    Tendsto (fun t => F t/t^l) puncture (𝓝 0) := by
  obtain ⟨C,_,he⟩ := h
  have ht : Tendsto (fun t : ℝ => C*t^(k-l)) puncture (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp (pow_start (Nat.sub_pos_of_lt hl))).1.const_mul C
  apply squeeze_zero_norm' _ ht
  filter_upwards [he,eventually_between] with t hv hp
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hp.1 l),div_le_iff₀ (pow_pos hp.1 l),
    mul_assoc,← pow_add,Nat.sub_add_cancel hl.le]
  exact hv

end Arcs

end MatrixComplexity.LimitedRandomness
