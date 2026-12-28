import MatrixComplexityLean.MemoryAccess

/-! # Covering the coordinate grid by translates of a dense set -/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention

open CircuitWork ArithmeticInputCode MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler
open Set

variable {n d q : ℕ}

open DeltaRule CircuitWork
open scoped BigOperators

variable {X : Type} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {E S : Finset X}

def uncovered (S E : Finset X) (t : X) := S.filter fun x => x - t ∉ E

theorem translate_average (S E : Finset X) :
    ∑ t : X, (uncovered S E t).card = S.card * (Fintype.card X - E.card) := by
  have h (t : X) : (uncovered S E t).card = ∑ x ∈ S, if x - t ∉ E then 1 else 0 := by
    simp only [Finset.sum_boole,uncovered,Nat.cast_id]
  have he (x : X) : (∑ t : X, if x - t ∉ E then 1 else 0) = Fintype.card X - E.card := by
    refine ((Equiv.subLeft x).sum_comp (fun u => if u ∉ E then (1:ℕ) else 0)).trans ?_
    simp only [Finset.sum_boole,Nat.cast_id]
    have hh : Finset.univ.filter (fun x => x ∉ E) = Eᶜ := by ext; simp
    rw [hh,Finset.card_compl]
  simp only [h]
  rw [Finset.sum_comm]
  simp only [he,Finset.sum_const,smul_eq_mul]

theorem choose_translate (S E : Finset X) :
    ∃ t, ((uncovered S E t).card : ℝ) ≤ S.card*(1 - (E.card:ℝ)/Fintype.card X) := by
  have hn : 0 < (Fintype.card X : ℝ) := by positivity
  have h (t : X) : ((uncovered S E t).card : ℝ) ≤ S.card*(1 - (E.card:ℝ)/Fintype.card X) ↔
      (uncovered S E t).card * Fintype.card X ≤ S.card * (Fintype.card X - E.card) := by
    rw [← Nat.cast_le (α := ℝ),Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (Finset.card_le_univ _)]
    rw [← one_mul (1 : ℝ),one_mul]
    rw [show 1 - (E.card:ℝ)/Fintype.card X =
        (Fintype.card X - (E.card:ℝ))/Fintype.card X by field_simp,
        ← mul_div_assoc,le_div_iff₀ hn]
  simp_rw [h]
  by_contra! he
  have hl := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => he t)
  conv_rhs at hl => rw [← Finset.sum_mul,translate_average]
  simp [mul_comm] at hl

theorem covering (E : Finset X) (j : ℕ)
    (h : (Fintype.card X : ℝ)*(1 - (E.card:ℝ)/Fintype.card X)^j < 1) :
    ∃ t : Fin j → X, ∀ x, ∃ i, x - t i ∈ E := by
  let f := 1 - (E.card:ℝ)/Fintype.card X
  have hf : 0 ≤ f := sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < Fintype.card X)).mpr
    (by exact_mod_cast Finset.card_le_univ E))
  have recov (l : ℕ) : ∃ (S : Finset X) (t : Fin l → X),
      (S.card:ℝ) ≤ Fintype.card X*f^l ∧ ∀ x, x ∉ S → ∃ i, x - t i ∈ E := by
    induction l with
    | zero => exact ⟨Finset.univ,Fin.elim0,by simp,fun x hx => (hx (Finset.mem_univ x)).elim⟩
    | succ l ih =>
      obtain ⟨S,t,hs,ht⟩ := ih
      obtain ⟨v,hv⟩ := choose_translate S E
      refine ⟨uncovered S E v,Fin.cons v t,hv.trans ?_,?_⟩
      · rw [pow_succ,← mul_assoc]
        exact mul_le_mul_of_nonneg_right hs hf
      · intro x hx
        by_cases e : x ∈ S
        · exact ⟨0,by simpa [uncovered,e] using hx⟩
        obtain ⟨i,hi⟩ := ht x e
        exact ⟨i.succ,by simpa using hi⟩
  obtain ⟨S,t,hs,ht⟩ := recov j
  have h0 : S.card < 1 := by exact_mod_cast hs.trans_lt h
  have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
  exact ⟨t,fun x => ht x (by simp [he])⟩

variable {m j r : ℕ} {F J R : Type} [DecidableEq J] [Fintype J] [Fintype R]

theorem dense_access [NeZero n] [NeZero m] (p : F → Fin n × Fin m)
    (ha : Access J R p) (E : Finset (Fin n × Fin m)) (he : ∀ o ∈ E, ∃ f, p f = o)
    (hj : ((n*m:ℕ):ℝ)*(1 - (E.card:ℝ)/(n*m:ℕ))^j < 1) :
    rectRank n (Fintype.card J) m ≤ j * Fintype.card R := by
  obtain ⟨t,ht⟩ := covering E j (by simpa using hj)
  let v (i : Fin j) (f : F) := ((p f).1 + (t i).1, (p f).2 + (t i).2)
  have h (i : Fin j) : Access J R (v i) := ha.merge (· + (t i).1) (· + (t i).2)
  have hv : Function.Surjective fun z : Fin j × F => v z.1 z.2 := by
    intro x
    obtain ⟨i,hi⟩ := ht x
    obtain ⟨f,hf⟩ := he _ hi
    refine ⟨(i,f),?_⟩
    change p f + t i = x
    rw [hf,sub_add_cancel]
  obtain ⟨D⟩ := (Access.stack h).full hv
  let a := (Fintype.equivFin J).symm
  let e : Fin (j * Fintype.card R) ≃ Fin j × R :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin R).symm)
  let T := D.reindexTerms e
  refine rectRank_le ⟨⟨fun t x => T.left t (x.1,a x.2),fun t y => T.right t (a y.1,y.2),
    T.output,?_⟩⟩
  intro x y z
  simpa only [rectangularCoefficients,a.injective.eq_iff] using T.computes (x.1,a x.2) (a y.1,y.2) z

/-- Lemma 4.1. Translating the pivot measurements suffices. -/
theorem dense_projection [NeZero n] [NeZero m] (W : Submodule ℝ (Fin n × Fin m → ℝ))
    (D : CoefficientDecomposition (projectedCoefficients
      (rectangularCoefficients (I := Fin n) (J := Fin d) (K := Fin m)) W) (Fin r))
    (hj : ((n*m:ℕ):ℝ)*(1 - (Module.finrank ℝ W : ℝ)/(n*m:ℕ))^j < 1) :
    rectRank n d m ≤ j*r := by
  obtain ⟨E,hE,h⟩ := access_pivots W (le_refl _) D
  have hh := dense_access (j := j) _ h E (fun o ho => ⟨⟨o,ho⟩,rfl⟩) (by rw [hE]; exact hj)
  simpa using hh

end MatrixComplexity.MemoryRecomputationAttention
