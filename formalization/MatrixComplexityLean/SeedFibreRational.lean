import MatrixComplexityLean.SeedFibreDimension

/-! # Invariant rational frames in open sets of matrices -/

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

namespace Dimension
open Slice
local notation "ι" => RingHom.id ℝ
variable {f : (I → ℝ) → A → ℝ} {E : Set (I → ℝ)}

theorem rational (q : ℚ) : Invariant (q:ℝ) := by
  intro K inst σ δ
  have hz (n : ℤ) : δ (σ (n:ℝ)) = 0 := by
    have he := map_zsmul δ.toAddMonoidHom n (1:K)
    change δ _ = n • δ 1 at he
    simpa using he
  have hn : σ (q.den:ℝ) ≠ 0 := (map_ne_zero σ).mpr (by positivity)
  rw [Rat.cast_def,map_div₀,δ.quot _ hn, hz,zero_div]
  simpa using hz q.den

theorem hit_open (U : Set (J × I → ℝ)) (ho : IsOpen U) (h : U.Nonempty) :
    ∃ B ∈ U, Fixed (Function.curry B) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  choose r hr hr' using fun i => exists_rat_btwn (show x i - ε < x i by linarith)
  refine ⟨fun i => (r i:ℝ),hb ?_,fun j i => rational (r (j,i))⟩
  rw [Metric.mem_ball,dist_pi_lt_iff he]
  intro i
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hr i,hr' i]

theorem avoid (V : A → Set (J × I → ℝ))
    (hc : ∀ i, IsClosed (V i)) (ht : ∀ i, interior (V i) = ∅) :
    ∃ B : J × I → ℝ, Fixed (Function.curry B) ∧ ∀ i, B ∉ V i := by
  have ho (i : A) := (hc i).isOpen_compl
  have hd (i : A) : Dense (V i)ᶜ := by
    rw [dense_iff_closure_eq,closure_compl,ht,compl_empty]
  obtain ⟨B,hB,hf⟩ := hit_open _ (isOpen_iInter_of_finite ho)
    (dense_iInter_of_isOpen ho hd).nonempty
  exact ⟨B,hf,mem_iInter.mp hB⟩

end Dimension

end MatrixComplexity.LimitedRandomness
