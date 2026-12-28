import MatrixComplexityLean.SeedRestriction

/-! # A sharp overlap bound for two restrictions of one measurement space -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

variable [RCLike F] [Fintype P] [Fintype D] [Fintype Q]

def bad (S : Finset (P×D)) (u : ℕ) := Finset.univ.filter fun i => (row S i).card < u

theorem bad_count (S : Finset (P×D)) (hu : u ≤ Fintype.card D)
    (hr : Fintype.card P * Fintype.card D ≤ S.card+r) :
    (bad S u).card ≤ r/(Fintype.card D-u+1) := by
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  have hb (i : P) : (row S i).card +
      (if i ∈ bad S u then Fintype.card D-u+1 else 0) ≤ Fintype.card D := by
    have hc := Finset.card_le_univ (row S i)
    simp only [bad,Finset.mem_filter,Finset.mem_univ,true_and]
    split <;> omega
  have ht := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hb i
  rw [Finset.sum_add_distrib,row_count,← Finset.sum_filter] at ht
  simp at ht
  omega

variable {S : Finset (P×D)} {T : Finset (D×Q)} {E : Finset (P×Q)}

@[simp] theorem reverse_full (P Q : Type) [Fintype P] [Fintype Q] :
    reverse (Finset.univ : Finset (P×Q)) = Finset.univ := by ext; simp

@[simp] theorem reverse_card (E : Finset (P×Q)) : (reverse E).card = E.card := Finset.card_map _

@[simp] theorem reverse_reverse (E : Finset (P×Q)) : reverse (reverse E) = E := by ext; simp

theorem Board.swap (h : Board F D E r) : Board F D (reverse E) r := by
  have ht := (BR.flip h).pull
    (fun f : Mat F Q D => fun i : D×Q => f i.swap)
    (fun g : Mat F D P => fun i : P×D => g i.swap)
    (fun e : reverse E => ⟨_,mem_reverse.mp e.property⟩)
  unfold Board
  convert ht using 1
  funext x y e
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem lost (S : Finset (P×D)) (E : Finset (P×Q)) (u : ℕ) :
    E.card ≤ (survives S E u).card + (bad S u).card * Fintype.card Q := by
  let L := survives S E u
  let B := bad S u ×ˢ (Finset.univ : Finset Q)
  have he : E ⊆ L ∪ B := by
    intro e he
    simp [L,survives,B,bad,he]
    grind
  simpa only [L,B,Finset.card_product,Finset.card_univ] using
    (Finset.card_le_card he).trans (Finset.card_union_le L B)

theorem overlap (S : Finset (P×D)) (T : Finset (D×Q)) (E : Finset (P×Q)) (u : ℕ) :
    E.card ≤ (survives S E u).card + (survives (reverse T) (reverse E) u).card +
      (bad S u).card*(bad (reverse T) u).card := by
  let L := survives S E u
  let R := reverse (survives (reverse T) (reverse E) u)
  let B := bad S u ×ˢ bad (reverse T) u
  have he : E ⊆ L ∪ R ∪ B := by
    intro e he
    simp [L,R,B,survives,bad,he]
    grind
  simpa only [L,R,B,Finset.card_product,reverse_card] using
    (Finset.card_le_card he).trans ((Finset.card_union_le (L ∪ R) B).trans
      (Nat.add_le_add_right (Finset.card_union_le L R) _))

theorem Coord.right (h : Coord F Finset.univ T E r) (u : ℕ) :
    Board F (Fin u) (reverse (survives (reverse T) (reverse E) u)) r := by
  have h' := h.swap
  rw [reverse_full] at h'
  exact (h'.left u).swap

end MatrixComplexity.LimitedRandomness
