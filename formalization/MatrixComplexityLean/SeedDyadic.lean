import MatrixComplexityLean.SeedPowers
import MatrixComplexityLean.SeedColumns

/-! # A rectangle losing only a linear factor in the tensor power -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

def row (E : Finset (P×Q)) (i : P) [Fintype Q] := Finset.univ.filter fun j => (i,j) ∈ E

@[simp] theorem row_iff {E : Finset (P×Q)} [Fintype Q] {i : P} {j : Q} :
    j ∈ row E i ↔ (i,j) ∈ E := by simp [row]

variable [Fintype P] [Fintype D] [Fintype Q] [RCLike F] {E : Finset (P×Q)}

theorem row_count (E : Finset (P×Q)) : (∑ i, (row E i).card) = E.card := by
  calc
    _ = ∑ i, ∑ j, if (i,j) ∈ E then 1 else 0 := by
      simp only [row,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    _ = E.card := by
      rw [← Fintype.sum_prod_type' (fun i j => if (i,j) ∈ E then 1 else 0)]
      simp [← Finset.sum_filter]

theorem Board.wide (ht : Board F D E r) {S : Finset P} (h : ∀ i ∈ S, v ≤ (row E i).card) :
    Full F (Fin S.card) D (Fin v) r := by
  let ι := S.equivFin.symm
  have he (i : Fin S.card) : Nonempty (Fin v ↪ row E (ι i).val) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,Fintype.card_coe] using h _ (ι i).property)
  exact ht.rect (ι.toEmbedding.trans (Function.Embedding.subtype _))
    (fun i => ((he i).some).trans (Function.Embedding.subtype _))
    (fun i j => row_iff.mp (((he i).some j).property))

theorem Board.dyadic (ht : Board F D E r) (he : 0 < E.card)
    (hm : Fintype.card Q < 2^m) (hm' : 0 < m) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ≤ Fintype.card P ∧ v ≤ Fintype.card Q ∧
      E.card ≤ 2*m*(u*v) ∧ Full F (Fin u) D (Fin v) r := by
  let S (l : ℕ) := Finset.univ.filter (fun i => 2^l ≤ (row E i).card)
  let size (l : ℕ) := (S l).card * 2^l
  obtain ⟨l,_,hl⟩ := Finset.exists_max_image (Finset.range m) size
    (Finset.nonempty_range_iff.mpr hm'.ne')
  have hb (i : P) : (row E i).card ≤ ∑ t ∈ Finset.range m,
      if i ∈ S t then 2*2^t else 0 := by
    by_cases h : (row E i).card = 0
    · simp [h]
    let t := Nat.log 2 (row E i).card
    have ht : t ∈ Finset.range m := Finset.mem_range.mpr
      ((Nat.log_lt_iff_lt_pow (by decide) h).mpr ((Finset.card_le_univ _).trans_lt hm))
    have hi : i ∈ S t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.pow_log_le_self 2 h⟩
    refine le_trans ?_ (Finset.single_le_sum (f:=fun t => if i ∈ S t then 2*2^t else 0)
      (fun _ _ => Nat.zero_le _) ht)
    rw [if_pos hi,mul_comm]
    exact (show (row E i).card < 2^t*2 by rw [← pow_succ]; exact Nat.lt_pow_succ_log_self (by decide) _).le
  have hsize : E.card ≤ 2*m*size l := by
    rw [← row_count]
    refine (Finset.sum_le_sum (fun i _ => hb i)).trans ?_
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ ∈ Finset.range m, 2*size l := by
        apply Finset.sum_le_sum
        intro t ht
        simp [← Finset.sum_filter]
        simpa only [size,mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left 2 (hl t ht)
      _ = _ := by simp; ring
  have hpos : 0 < (S l).card := by
    by_contra! hh; have hu : size l = 0 := by simp [size,Nat.eq_zero_of_le_zero hh]
    rw [hu,mul_zero] at hsize; omega
  have hrow : ∀ i ∈ S l, 2^l ≤ (row E i).card := fun _ hi => (Finset.mem_filter.mp hi).2
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hpos
  exact ⟨_,_,hpos,pow_pos (by decide : 0 < 2) l,Finset.card_le_univ _,
    (hrow i hi).trans (Finset.card_le_univ _),hsize,ht.wide hrow⟩

end MatrixComplexity.LimitedRandomness
