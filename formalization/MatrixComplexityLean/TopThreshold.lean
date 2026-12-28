import MatrixComplexityLean.TopRouting

/-! # Rectangular thresholds and an actual path with simultaneous lower bounds -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]

variable {g m n b r c d l : ℕ} {rev : Bool} {F V B : Type} [Fintype F] [Fintype V] [Fintype B]

def rowQ (p : Rows g m) : Fin b ⊕ Fin n → Wire (Products g m b n) :=
  Sum.elim (fun k => .take (.inl (.inl (p.1,p.2,k))))
    (fun j => .take (.inr (p.1,p.2,j)))

def rowC (p : Fin g × Fin n) : Fin b ⊕ Fin n → Wire (Products g m b n) :=
  Sum.elim (fun k => .take (.inl (.inr (p.1,k,p.2))))
    (fun j => .fixed (if j = p.2 then -1 else 0))

def colQ (p : Rows g m) : Fin b ⊕ Fin m → Wire (Products g m b n) :=
  Sum.elim (fun k => .take (.inl (.inl (p.1,p.2,k))))
    (fun i => .fixed (if i = p.2 then -1 else 0))

def colC (p : Fin g × Fin n) : Fin b ⊕ Fin m → Wire (Products g m b n) :=
  Sum.elim (fun k => .take (.inl (.inr (p.1,k,p.2))))
    (fun i => .take (.inr (p.1,i,p.2)))

theorem row_score (t : Fin g) (i : Fin m) (j : Fin n) (u : Data (Factors g m b n))
    (z : Data (Entries g m n)) :
    duel (rowQ (t,i)) (rowC (t,j)) (Sum.elim u z) =
      joinedValue (products g m b n) u (t,i,j) - z (t,i,j) := by
  simp [duel,Fintype.sum_sum_type,rowQ,rowC,Wire.read,products_apply,mul_ite,sub_eq_add_neg]

theorem col_score (t : Fin g) (i : Fin m) (j : Fin n) (u : Data (Factors g m b n))
    (z : Data (Entries g m n)) :
    duel (colQ (t,i)) (colC (t,j)) (Sum.elim u z) =
      joinedValue (products g m b n) u (t,i,j) - z (t,i,j) := by
  simp [duel,Fintype.sum_sum_type,colQ,colC,Wire.read,products_apply,ite_mul,sub_eq_add_neg]

variable {P : Data (Batch r c d) → Data Y}

theorem grouped_scheme (hp : Target P l rev) (hr : g * m ≤ r)
    (hc : g + (g * n + l) ≤ c) (hd : b + n + 2 ≤ d) :
    Scheme P (joinedValue (products g m b n)) := by
  exact routed hp _ rowQ rowC hr hc (by simpa using hd)
    (by intros; simp [duel,rowQ,rowC,Fintype.sum_sum_type,Wire.read])
    row_score (fun _ _ _ => trivial)

theorem rectangular_scheme (hp : Target P 0 rev) (hr : m ≤ r)
    (hc : 1 + n ≤ c) (hd : b + min m n ≤ d) :
    Scheme P (joinedValue (products 1 m b n)) := by
  rcases le_total m n with h|h
  · rw [min_eq_left h] at hd
    exact single hp _ colQ colC hr hc (by simpa using hd) col_score
  · rw [min_eq_right h] at hd
    exact single hp _ rowQ rowC hr hc (by simpa using hd) row_score

theorem scheme_rational {T : Tensor I J L} {tree : ArithmeticDecisionTree (Batch r c d) 0}
    (ht : IsRationalDecisionTree tree) (hs : Solves tree univ P) (hf : FiniteOutput P)
    (h : Scheme P (joinedValue T)) :
    ∃ U ∈ tree.paths .empty [], ∃ x, U.realized x ∧
      Fintype.card L ≤ comparisons U ∧ Border T (2 * nonlinear U) := by
  obtain ⟨w,p,D,_,ho,hz,hw⟩ := h
  refine prediction_orthant ht hs hf w p D ⟨ho,0,?_⟩ hw
  have h0 : Sum.elim (0 : Data (I ⊕ J)) (joinedValue T 0) = 0 := by
    funext i; cases i <;> simp [joinedValue,bilinearValue]
  rw [h0]
  exact hz

theorem rational_square {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    (tree : ArithmeticDecisionTree (Batch N N N) 0) (ht : IsRationalDecisionTree tree)
    (hs : Solves tree univ predict) :
    ∃ U ∈ tree.paths .empty [], ∃ x, U.realized x ∧
      (N/2)^2 ≤ comparisons U ∧ Border (products 1 (N/2) (N/2) (N/2)) (2 * nonlinear U) := by
  simpa [Entries,sq] using scheme_rational ht hs (predict_finite _ _ _)
    (rectangular_scheme (m := N/2) (n := N/2) (b := N/2) (target_predict _ _ _)
    (by omega) (by omega) (by omega))

theorem rational_grouped {tree : ArithmeticDecisionTree (Batch r c d) 0}
    (ht : IsRationalDecisionTree tree) (hs : Solves tree univ P) (hp : Target P l rev)
    (hr : g*b ≤ r) (hc : g + (g*b + l) ≤ c) (hd : b+b+2 ≤ d) :
    ∃ U ∈ tree.paths .empty [], ∃ x, U.realized x ∧
      g*b^2 ≤ comparisons U ∧ Border (products g b b b) (2 * nonlinear U) := by
  simpa [Entries,sq] using scheme_rational ht hs hp.1 (grouped_scheme hp hr hc hd)

end MatrixComplexity.BatchedTop1
