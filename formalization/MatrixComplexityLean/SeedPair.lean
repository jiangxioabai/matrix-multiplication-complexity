import MatrixComplexityLean.SeedOverlap

/-! # One common set of measurements on two restricted domains -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

variable [RCLike F] [Fintype P] [Fintype D] [Fintype Q]
abbrev size (I : Type) [Fintype I] := Fintype.card I
abbrev Space (F P Q : Type) [RCLike F] := Submodule F (Mat F P Q)

def leftCost (U : Space F P D) (W : Space F P Q) (r : ℕ) :=
  Bound (P:=P) (D:=D) (Q:=Q) (F:=F) U univ W r
def rightCost (V : Space F D Q) (W : Space F P Q) (r : ℕ) :=
  Bound (P:=P) (D:=D) (Q:=Q) (F:=F) univ V W r

variable {U : Space F P D} {V : Space F D Q} {W : Space F P Q}

structure RestrictedPair (F P D Q : Type) [RCLike F] [Fintype P] [Fintype D] [Fintype Q]
    (a b j r : ℕ) : Prop where
  recovers : ∃ (U : Space F P D) (V : Space F D Q) (W : Space F P Q),
    size P * size D ≤ Module.finrank F U + a ∧
    size D * size Q ≤ Module.finrank F V + b ∧ j ≤ Module.finrank F W ∧
    leftCost U W r ∧ rightCost V W r

theorem RestrictedPair.boards (h : RestrictedPair F P D Q a b j r)
    (hu : u ≤ size D) :
    ∃ L R : Finset (P×Q), Board F (Fin u) L r ∧ Board F (Fin u) R r ∧
      j ≤ L.card + R.card + a/(size D-u+1) * (b/(size D-u+1)) ∧
      j ≤ L.card + a/(size D-u+1) * size Q ∧ j ≤ R.card + b/(size D-u+1)*size P := by
  obtain ⟨U,V,W,ha,hb,hj,hL,hR⟩ := h.recovers
  obtain ⟨w⟩ := has_weights P D Q
  let S := pivots U w.a
  let T := pivots V w.b
  let E := pivots W w.c
  have hc : j ≤ E.card := hj.trans (pivots_size W w.c)
  have hl := degenerate (F:=F) (U:=U) (V:=⊤) (W:=W) w hL
  have hr := degenerate (F:=F) (U:=⊤) (V:=V) (W:=W) w hR
  rw [all_pivots] at hl hr
  have h1 := bad_count S hu (hr:=ha.trans (Nat.add_le_add_right (pivots_size U w.a) a))
  have h2 := bad_count (reverse T) hu (r:=b) (by
    rw [reverse_card,mul_comm]; exact hb.trans (Nat.add_le_add_right (pivots_size V w.b) b))
  refine ⟨_,_,hl.left u,hr.right u,?_,?_,?_⟩
  · rw [reverse_card]
    exact (hc.trans (overlap S T E u)).trans (Nat.add_le_add_left (Nat.mul_le_mul h1 h2) _)
  · exact (hc.trans (lost S E u)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h1) _)
  · rw [reverse_card]
    have ht := lost (reverse T) (reverse E) u
    rw [reverse_card] at ht
    exact (hc.trans ht).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h2) _)

theorem RestrictedPair.survivors (h : RestrictedPair F P D Q a b j r)
    (hp : 0 < size P) (hq : 0 < size Q) (hu : 0 < u) (hd : u ≤ size D) :
    ∃ m : ℕ, j ≤ 2*m + a/(size D-u+1) * (b/(size D-u+1)) ∧
      j ≤ m + a/(size D-u+1)*size Q ∧ j ≤ m + b/(size D-u+1)*size P ∧
      (0 < m → phi (size P) u (size Q) m ≤ r) := by
  obtain ⟨L,R,hL,hR,h1,h2,h3⟩ := h.boards hd
  refine ⟨max L.card R.card,by omega,by omega,by omega,?_⟩
  rcases le_total L.card R.card with hl|hr
  · rw [max_eq_right hl]
    intro hm
    simpa only [Fintype.card_fin] using hR.price hm (by simpa using hu)
  · rw [max_eq_left hr]
    intro hm
    simpa only [Fintype.card_fin] using hL.price hm (by simpa using hu)

theorem RestrictedPair.bound (h : RestrictedPair F P D Q a b j r)
    (hp : 0 < size P) (hq : 0 < size Q) (hu : 0 < u) (hd : u ≤ size D)
    (hm : 0 < m) (hs : 2*m ≤ j+1-a/(size D-u+1)*(b/(size D-u+1)) ∨
      m ≤ j-a/(size D-u+1)*size Q ∨ m ≤ j-b/(size D-u+1)*size P) :
    phi (size P) u (size Q) m ≤ r := by
  obtain ⟨l,h1,h2,h3,hl⟩ := h.survivors hp hq hu hd
  have he : m ≤ l := by omega
  exact (phi_mono (by exact_mod_cast hp) (by exact_mod_cast hu) (by exact_mod_cast hq)
    (by exact_mod_cast hm) (Nat.cast_le.mpr he)).trans (hl (hm.trans_le he))

end MatrixComplexity.LimitedRandomness
