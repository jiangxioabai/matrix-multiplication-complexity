import MatrixComplexityLean.PrecisionWitness

/-! # A uniform lower bound for fixed error on the cube -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


open PerExampleGradientClipping

def used (c : Code (Inputs n d) (Fin n)) :=
  clippingConsumedInputs c.program ∪
    Finset.univ.biUnion fun i => (clippingDirectInput c.program (c.port i)).toFinset

theorem used_card (c : Code (Inputs n d) (Fin n)) : (used c).card ≤ 2*c.arithmeticCount+n := by
  unfold used
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · simpa only [clippingProgramCost_eq_arithmeticCount] using! clippingConsumedInputs_card_le c.program
  · apply Finset.card_biUnion_le.trans
    apply le_trans _ (show (∑ _ : Fin n, 1:ℕ) ≤ n by simp)
    apply Finset.sum_le_sum
    intro i _
    cases clippingDirectInput c.program (c.port i) <;> simp

theorem row_used (hn : 2 ≤ n) (he : ε < Real.tanh ((l:ℝ)/2))
    (c : Code (Inputs n d) (Fin n)) (hc : ∀ x ∈ cube _, ∀ i, |c.value x i - att x i| ≤ ε)
    (i : Fin n) :
    (Finset.univ.filter (fun u : Fin d => qPort i u ∉ used c)).card < l := by
  by_contra! h
  obtain ⟨U,hU,hL⟩ := Finset.exists_subset_card_eq h
  obtain ⟨v,r,z,hv,_,hr,hz,hu,hf⟩ := balanced n
  have hh := he.trans_le (large_mean l r z (by positivity) (hr hn) hz hu)
  have heq : c.value (exampleRow i U v 1) i = c.value (exampleRow i U v (-1)) i := by
    apply eval_eq_of_agree_clippingInputDependencies
    intro a ha
    have hm : a ∈ used c := by
      rcases Finset.mem_union.mp ha with hc|hc
      · exact Finset.mem_union_left _ hc
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hc⟩)
    rcases a with ((⟨j,u⟩|a)|a)
    · have he' : ¬ (j=i ∧ u ∈ U) := by
        rintro ⟨rfl,hu'⟩
        exact (Finset.mem_filter.mp (hU hu')).2 hm
      simp [exampleRow,he']
    · rfl
    · rfl
  have h₁ := (abs_le.mp (hc _ (example_mem i U v hv (t:=1) (by norm_num)) i)).1
  have h₂ := (abs_le.mp (hc _ (example_mem i U v hv (t:=-1) (by norm_num)) i)).2
  rw [heq,example_att _ _ _ _ r z hf,hL,mul_one] at h₁
  rw [example_att _ _ _ _ r z hf,hL,mul_neg_one,neg_neg,add_comm (Real.exp (-(l:ℝ))),
    ← neg_sub (Real.exp (l:ℝ)),mul_neg,neg_div] at h₂
  linarith

theorem fixed_lower (hn : 2 ≤ n) (hd : l ≤ d) (he : ε < Real.tanh ((l:ℝ)/2))
    (ha : Approximates (cube (Inputs n d)) ε s) :
    n*(d-l) ≤ 2*s := by
  obtain ⟨f,⟨c,hc,_,hc'⟩,hf⟩ := ha
  let T (i : Fin n) := Finset.univ.filter fun u : Fin d => qPort i u ∈ used c
  have ht (i) : d-l+1 ≤ (T i).card := by
    have hh := row_used hn he c (fun x hx j => by rw [(hc' x hx).2]; exact hf _ hx _) i
    have hh' := Finset.card_filter_add_card_filter_not (s:=Finset.univ)
      (fun u : Fin d => qPort i u ∈ used c)
    rw [Finset.card_univ,Fintype.card_fin] at hh'
    unfold T
    omega
  let Φ (p : Σ _ : Fin n, Fin d) : Inputs n d := qPort p.1 p.2
  have hi : Function.Injective Φ := by
    rintro ⟨i,u⟩ ⟨j,v⟩ heq
    simp only [Φ,qPort,Sum.inl.injEq,Prod.mk.injEq] at heq
    rcases heq with ⟨rfl,rfl⟩
    rfl
  have hs : (Finset.univ.sigma T).image Φ ⊆ used c := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
  have hu := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ hi,Finset.card_sigma] at hu
  have hl := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ht i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_add,
    Nat.mul_one] at hl
  have := used_card c
  omega

theorem theorem_3_3 (hn : 2 ≤ n) (hd : l ≤ d) (he : 0 < ε)
    (hu : ε ≤ η) (ht : η < Real.tanh ((l:ℝ)/2)) :
    n*(d-l) ≤ 2*cost (cube (Inputs n d)) ε := by
  haveI : NeZero n := ⟨by omega⟩
  exact fixed_lower hn hd (hu.trans_lt ht) (cost_spec _ he.le)

end MatrixComplexity.AttentionPrecision
