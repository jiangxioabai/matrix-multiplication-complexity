import MatrixComplexityLean.ClippingMixedRank
import MatrixComplexityLean.CircuitGradientRank

/-! # A mixed-rank inequality using a local expression affine in the first parameter -/

noncomputable section

namespace MatrixComplexity.CircuitWork

open Set Filter BilinearAlgorithms PerExampleGradientClipping DeltaRule
open scoped Topology

variable {X I J K : Type*}

def slice (b l r : Data X) (u v : ℝ) : Data X := fun x => b x + u*l x + v*r x

theorem slice_mem [Fintype X] {V : Set (Data X)} {b : Data X} (h : V ∈ 𝓝 b) (l r : Data X) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), slice b l r p.1 p.2 ∈ V := by
  have hc : Continuous (fun p : ℝ × ℝ => slice b l r p.1 p.2) := by unfold slice; fun_prop
  have hz : slice b l r 0 0 = b := by funext; simp [slice]
  exact hc.continuousAt (x := (0,0)) (by simpa only [hz] using h)

theorem affine_rank [Fintype X] {s : ℕ} {V : Set (Data X)} {F : Data X → Data K}
    (ho : IsOpen V) (hne : V.Nonempty) (hc : EAC V F s)
    (l : I → Data X) (r : J → Data X) (T : I × J × K → ℝ)
    (he : ∀ b i j k, ∃ (g : ℝ → ℝ) (h : ℝ), ∀ u v,
      F (slice b (l i) (r j) u v) k = g v + u * (h + v * T (i,j,k))) :
    CoefficientRankAtMost T (2*s) := by
  obtain ⟨b,hb⟩ := hne
  obtain ⟨c,hw,_,hv⟩ := hc
  choose g h e using fun p : I × J × K => he b p.1 p.2.1 p.2.2
  refine rank_mono (coefficientRankAtMost_of_local_mixed_formula c.program b
    (fun x i => l i x) (fun x j => r j x) c.port (hv _ hb).1 g h T ?_)
    (Nat.mul_le_mul_left 2 ((nonlinear_le _).trans hw))
  intro p
  filter_upwards [slice_mem (ho.mem_nhds hb) (l p.1) (r p.2.1)] with t ht
  exact (congrFun (hv _ ht).2 p.2.2).trans (e p t.1 t.2)

theorem matrix_unit_product [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (i : I × J) (j : J × K) (o : I × K) :
    (Matrix.single i.1 i.2 (1 : ℝ) * Matrix.single j.1 j.2 (1 : ℝ)) o.1 o.2 =
      rectangularCoefficients i j o := by
  rcases i with ⟨i,k⟩
  rcases j with ⟨k',j⟩
  by_cases h : k = k'
  · subst k'
    rw [Matrix.single_mul_single_same]
    simp [rectangularCoefficients,Matrix.single_apply,and_comm,and_left_comm]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ h (1:ℝ)]
    simp [rectangularCoefficients,h]

end MatrixComplexity.CircuitWork
