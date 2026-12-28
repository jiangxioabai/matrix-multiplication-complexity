import MatrixComplexityLean.TopFinite

/-! # Retaining half-size square blocks for unordered lists -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


variable {N m k l : ℕ} {rev : Bool} {F : Data (Batch N N N) → Data Y}

/-- A constant dummy gets score one from the negative coordinate vector
in the query. There is no loss in the width for the square embedding. -/
theorem square_scheme (h : Target F l rev) (hw : 2*m ≤ N) (hl : 1+m+l ≤ N) :
    Scheme F (joinedValue (products 1 m m m)) := by
  let q : Rows 1 m → Fin m ⊕ Fin m → Wire (Products 1 m m m) := colQ
  let w : Fin 1 × Fin m → Fin m ⊕ Fin m → Wire (Products 1 m m m) := colC
  let a : Label 1 (Fin m) l → Fin m ⊕ Fin m → Wire (Products 1 m m m) :=
    Sum.elim (fun _ _ => .fixed 0) (Sum.elim w (fun _ => Sum.elim (fun _ => .fixed 0)
      (fun _ => .fixed (-1))))
  have ha (t i v x) : duel (q (t,i)) (a (.inl v)) x = 0 := by simp [a,duel,Wire.read]
  obtain ⟨e,j,k,p,D,hD,h0,hs⟩ := winner h q a (by simp; omega) (by simp; omega)
    (by simp; omega)
    (by intros; rw [ha]) (fun _ _ _ he => (he (Subsingleton.elim ..)).elim)
    (fun _ _ _ _ he => (he (Subsingleton.elim ..)).elim) (by
      intro t i u
      rw [ha]
      simp [q,colQ,a,duel,Wire.read,Fintype.sum_sum_type,ite_mul])
  refine ⟨flipWires rev (layout e j k q a),p,D,trivial,hD,h0,?_⟩
  intro u z hu
  rw [flip_encode]
  refine (hs _ hu).trans ?_
  simp only [ha]
  change (∀ t i j, duel (q (t,i)) (w (t,j)) (Sum.elim u z) ≤ 0) ↔ _
  simp [q,w,col_score,sub_nonpos,Entries]

def SquareTask (F : Data (Batch N N N) → Data Y) :=
  ∃ l rev, 1+N/2+l ≤ N ∧ Target F l rev

theorem ordered_square (hk : k ≤ N) (hp : 0 < k) :
    SquareTask (ordering (r := N) (d := N) hk) :=
  ⟨0,false,by omega,target_ordering _ _ hk hp⟩

theorem unordered_square (h : Unordered F k) (hk : k < N) (hp : 0 < k) : SquareTask F := by
  cases k with
  | zero => omega
  | succ k =>
    by_cases he : 1+N/2+k ≤ N
    · exact ⟨k,false,he,target_small h⟩
    · exact ⟨N-(k+1)-1,true,by omega,target_large h (by omega)⟩

theorem exact_square_path (h : SquareTask F)
    {T : ArithmeticDecisionTree (Batch N N N) 0}
    (ht : IsRationalDecisionTree T) (hs : Solves T univ F) :
    ∃ P ∈ T.paths .empty [], ∃ x, P.realized x ∧ (N/2)^2 ≤ comparisons P ∧
      Border (products 1 (N/2) (N/2) (N/2)) (2*nonlinear P) := by
  obtain ⟨l,r,hl,h⟩ := h
  simpa [Entries,sq] using scheme_rational ht hs h.1
    (square_scheme h (m := N/2) (by omega) hl)

theorem extended_paths (wilkie : Wilkie)
    {d : ℕ} {P : Data (Batch N N d) → Data Y} (hf : Task P)
    {T : ArithmeticDecisionTree (Batch N N d) 0} (hs : Solves T univ P)
    (hd : 32 ≤ d) (hn : d ≤ N) :
    ∃ A ∈ T.paths .empty [], ∃ x, A.realized x ∧ charge N d ≤ factor*12*nonlinear A := by
  obtain ⟨b,g,h⟩ := packing hd hn
  obtain ⟨l,r,hl,hf⟩ := hf
  have hh := h.width
  obtain ⟨w,p,D,_,ho,hz,hw⟩ := grouped_scheme (m := b) (b := b) hf h.rows
    (h.labels_single hl) (by omega)
  obtain ⟨A,hA,B,hB,x,y,hx,hy,hb⟩ := opposite_calls wilkie (products g b b b)
    hs hf.1 w p D ho hz hw
  have hh' : charge N d ≤ factor*6*((nonlinear A:ℝ)+nonlinear B) := by
    simpa using group_cost h hb
  have he := factor_pos
  rcases le_total (nonlinear A:ℝ) (nonlinear B:ℝ) with hu|hu
  · exact ⟨B,hB,y,hy,by nlinarith⟩
  · exact ⟨A,hA,x,hx,by nlinarith⟩

end MatrixComplexity.BatchedTop1
