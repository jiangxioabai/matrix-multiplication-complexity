import MatrixComplexityLean.TopHankel

/-! # Recovering the support size and a joint perturbation by a product tree -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


open Finset ArithmeticFormula

def coeff (z : Data I) (k : ℕ) :=
  ∑ S ∈ (univ : Finset I).powersetCard k, ∏ i ∈ S, z i ^ 2

def support (z : Data I) := univ.filter (fun i => z i ≠ 0)

def FastProductTree (C : ℕ) :=
  ∀ (I : Type) [Fintype I], DF
    (fun z : Data I => fun k : Fin (Fintype.card I+1) =>
      ∑ S ∈ (univ : Finset I).powersetCard k.val, ∏ i ∈ S, z i)
    (fast C (Fintype.card I))

theorem coeff_cost {C : ℕ} (h : FastProductTree C) {k : ℕ} (hk : k ≤ Fintype.card I) :
    ScalarCost (fun z : Data I => coeff z k) (Fintype.card I + fast C (Fintype.card I)) := by
  have hs : DF (fun z : Data I => fun i => z i ^ 2) (Fintype.card I) := by
    simpa [sq] using! df_op .mul (id : I → I) id
  exact (hs.thenDo (h I)).view (fun _ : Unit => ⟨k,by omega⟩)

theorem coeff_nonneg (z : Data I) (k : ℕ) : 0 ≤ coeff z k :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => sq_nonneg _

theorem zero_prod (z : Data I) (S : Finset I) (h : ¬S ⊆ support z) :
    ∏ i ∈ S, z i ^ 2 = 0 := by
  obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp h
  have he : z i = 0 := by simpa [support] using hn
  exact prod_eq_zero hi (by simp [he])

theorem coeff_test (z : Data I) (k : ℕ) : coeff z k ≠ 0 ↔ k ≤ (support z).card := by
  constructor
  · intro h
    by_contra hn
    exact h (sum_eq_zero fun S hs => zero_prod z S fun e =>
      hn ((mem_powersetCard.mp hs).2 ▸ card_le_card e))
  · intro h
    obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr h
    obtain ⟨hs,hk⟩ := mem_powersetCard.mp hS
    exact ne_of_gt (sum_pos' (fun _ _ => prod_nonneg fun _ _ => sq_nonneg _)
      ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hk⟩,
        prod_pos fun a ha => sq_pos_of_ne_zero (mem_filter.mp (hs ha)).2⟩)

theorem coeff_last (z : Data I) :
    coeff z (support z).card = ∏ i ∈ support z, z i ^ 2 := by
  apply sum_eq_single_of_mem _ (mem_powersetCard.mpr ⟨subset_univ _,rfl⟩)
  intro T ht hn
  exact zero_prod z T fun he => hn
    (eq_of_subset_of_card_le he (mem_powersetCard.mp ht).2.ge)

theorem unit_bound (z : Data I) (i : I) (hi : z i ≠ 0) :
    coeff z (support z).card ≤ z i ^ 2 * coeff z ((support z).card-1) := by
  classical
  have hm : i ∈ support z := mem_filter.mpr ⟨mem_univ _,hi⟩
  rw [coeff_last,← mul_prod_erase _ _ hm]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun S : Finset I => ∏ i ∈ S, z i ^ 2) (fun _ _ => prod_nonneg fun _ _ =>
    sq_nonneg _) (mem_powersetCard.mpr ⟨subset_univ _,card_erase_of_mem hm⟩)) (sq_nonneg _)

theorem gap_zero (z : Data I) {k : ℕ} (hk : (support z).card = k) :
    0 < coeff z k ∧ ∀ i, z i ≠ 0 →
      coeff z k < |z i| * (2*(coeff z k+coeff z (k-1))) := by
  subst k
  have he := lt_of_le_of_ne (coeff_nonneg z (support z).card)
    ((coeff_test z _).mpr le_rfl).symm
  exact ⟨he,fun i hi => ratio_bound he (coeff_nonneg ..) (unit_bound z i hi)⟩

end MatrixComplexity.BatchedTop1
