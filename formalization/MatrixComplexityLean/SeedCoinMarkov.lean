import MatrixComplexityLean.SeedCoinPaths

/-! # Truncating the accepting paths under an expected gate budget -/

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


theorem pay_mono (h : t₀ ⊆ s) (f g : A → ℕ) :
    pay t₀ f (fun i => g i) ≤ pay s f (fun i => g i) :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ =>
    mul_nonneg (prob_pos _).le (Nat.cast_nonneg _)

theorem Valid.cheap (h : P.Valid c ε) (u : XY p d q → ℝ) (hm : P.Mean P.gates B)
    (hT : 0 < T) (hd : 0 < δ) (hb : 144*B ≤ δ*T) :
    ∃ s, P.live (graphPoint u) s ∧ c-δ ≤ mass s P.depth ∧
      ∀ i ∈ s, 72*(P.gates i:ℝ) < T := by
  obtain ⟨s,hs,hh⟩ := h.complete _ (correct_graph u) (c-δ/2) (by linarith)
  let t := s.filter (fun i => 72*(P.gates i:ℝ) < T)
  have ht : t ⊆ s := Finset.filter_subset _ _
  refine ⟨t,fun i hi => hs i (ht hi),?_,fun i hi => (Finset.mem_filter.mp hi).2⟩
  have hu : mass (s \ t) P.depth * T ≤ 72*pay (s \ t) P.depth (fun i => P.gates i) := by
    rw [mass,pay,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hi
    have hh' : T ≤ 72*(P.gates i:ℝ) := le_of_not_gt fun he => h₂ (Finset.mem_filter.mpr ⟨h₁,he⟩)
    rw [mul_left_comm (72:ℝ)]
    exact mul_le_mul_of_nonneg_left hh' (prob_pos _).le
  have hh' := (pay_mono (show s \ t ⊆ s from Finset.sdiff_subset) P.depth P.gates).trans (hm _ _ hs)
  have hv : mass (s \ t) P.depth ≤ δ/2 :=
    le_of_mul_le_mul_right (by linarith) hT
  have he : mass (s \ t) P.depth + mass t P.depth = mass s P.depth := Finset.sum_sdiff ht
  linarith
end Tape

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
