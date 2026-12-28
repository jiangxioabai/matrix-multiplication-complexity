import MatrixComplexityLean.MemoryColors

/-! # A labeling that preserves at least one sixth of the output grid -/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention

open CircuitWork ArithmeticInputCode MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler
open Set

variable {n d q : ℕ}

open Finset
variable {I K F : Type} [Fintype I] [DecidableEq I]
  [Fintype K] [DecidableEq K] [Fintype F]

def collisions (a : F → I) : ℕ := ∑ y, ∑ x, if a x = a y then 1 else 0

theorem collision_cs (a : F → I) :
    Fintype.card F ^ 2 ≤ (Finset.univ.image a).card * collisions a := by
  let E := Finset.univ.image a
  have ha : ∀ x ∈ Finset.univ, a x ∈ E := fun x hx => Finset.mem_image_of_mem a hx
  have hsum : ∑ i ∈ E, deg a i = Fintype.card F := by
    simpa [deg] using (Finset.card_eq_sum_card_fiberwise (f := a)
      (s := Finset.univ) (t := E) ha).symm
  have hc : ∑ i ∈ E, deg a i ^ 2 = collisions a := by
    simp only [collisions,← deg_sum]
    rw [← Finset.sum_fiberwise_of_maps_to ha (fun x => deg a (a x))]
    apply Finset.sum_congr rfl
    intro i _
    have e : ∑ x ∈ Finset.univ.filter (fun x => a x = i), deg a (a x) =
        ∑ _ ∈ Finset.univ.filter (fun x => a x = i), deg a i :=
      Finset.sum_congr rfl fun _ h => congrArg (deg a) (Finset.mem_filter.mp h).2
    rw [e,Finset.sum_const,smul_eq_mul,pow_two]
    rfl
  have h := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1:ℕ)) (deg a)
  simpa [hsum,hc] using h

theorem many_labels (h : ℕ) (hh : 0 < h) (p : F → I × K) (hp : Function.Injective p)
    (hc : Fintype.card F = h^2)
    (ha : ∀ i, deg (fun x => (p x).1) i ≤ 2*h)
    (hb : ∀ j, deg (fun x => (p x).2) j ≤ 2*h) :
    ∃ l : Labels I K h, h^2 ≤ 6*(Finset.univ.image (labelPair p l)).card := by
  letI : NeZero h := ⟨hh.ne'⟩
  let L := Labels I K h
  have hm (x y : F) := pair_sum h p x y
  have hbound (y : F) :
      ∑ l : L, h^2 * (∑ x, if labelPair p l x = labelPair p l y then 1 else 0) ≤
        Fintype.card L * (6*h^2) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply le_trans _ (Nat.mul_le_mul_left (Fintype.card L) (charge_degree h p hp hc ha hb y))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by rw [← Finset.mul_sum]; exact (hm x y).le
  have hu : (∑ l : L, h^2 * collisions (labelPair p l)) ≤ ∑ _ : L, h^2 * (6*h^2) := by
    unfold collisions
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hu := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hbound y)
    simp only [Finset.mul_sum] at hu
    exact hu.trans (by simp [hc,mul_left_comm])
  obtain ⟨l,_,hl⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hu
  have hpos : 0 < h^2 := by positivity
  have he := Nat.le_of_mul_le_mul_left hl hpos
  have ht := (collision_cs (labelPair p l)).trans (Nat.mul_le_mul_left _ he)
  rw [hc] at ht
  refine ⟨l,Nat.le_of_mul_le_mul_right ?_ hpos⟩
  rw [← pow_two]
  exact ht.trans_eq (by ring)

end MatrixComplexity.MemoryRecomputationAttention
