import MatrixComplexityLean.TopMargins
import MatrixComplexityLean.TopThreshold

/-! # Batched products encoded in thin tubes with reversed and dummy labels -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]

variable {g m n b r c d l : ℕ} {rev : Bool} {F V B : Type} [Fintype F] [Fintype V] [Fintype B]

def shiftSpeeds {C : Type} (a : C ↪ Fin c) (j : Fin d) (h : C → ℝ) : Data (Batch r c d) :=
  Sum.elim (fun _ => 0) (fun p => if p.2 = j then Function.extend a h (fun _ => 0) p.1 else 0)

theorem shifted_similarity {C : Type} (a : C ↪ Fin c) (j : Fin d) (h : C → ℝ)
    (x : Data (Batch r c d)) (i : Fin r) (v : C) (t : ℝ) (hu : x (.inl (i,j)) = 1) :
    similarity (x + t • shiftSpeeds a j h) i (a v) = similarity x i (a v) + t * h v := by
  simp [similarity,shiftSpeeds,a.injective.extend_apply,mul_add,Finset.sum_add_distrib,
    mul_ite,hu]

abbrev DualLabel (g b l : ℕ) := Label g (Fin b × Bool) l

def dualC (z : Fin g × Fin b × Bool) (k : Fin b ⊕ Fin b) :
    Wire (Products g b b b) :=
  let p := rowC (m := b) (b := b) (z.1,z.2.1) k
  if z.2.2 then p else p.flip

theorem dual_score (u : Data (Factors g b b b)) (z : Data (Entries g b b)) (v i j y) :
    duel (rowQ (v,i)) (dualC (v,j,y)) (Sum.elim u z) =
      (if y then joinedValue (products g b b b) u (v,i,j) - z (v,i,j)
       else z (v,i,j) - joinedValue (products g b b b) u (v,i,j)) := by
  cases y
  · have he := congrArg Neg.neg (row_score v i j u z)
    simpa [dualC,duel,Finset.sum_neg_distrib,neg_sub] using he
  · exact row_score v i j u z

theorem dual_zero (v t : Fin g) (i j : Fin b) (y : Bool) :
    duel (rowQ (v,i)) (dualC (t,j,y)) (Sum.elim 0 0) = 0 := by
  cases y <;> simp [duel,Fintype.sum_sum_type,dualC,rowQ,rowC,Wire.read]

def dualShift : DualLabel g b l → ℝ
  | .inr (.inl _) => -2
  | _ => 0

theorem dense_game {P : Data (Batch r c d) → Data Y} (hp : Target P l rev)
    (hr : g*b ≤ r) (hc : g + (g*(b*2) + l) ≤ c) (hd : b+b+2 ≤ d) :
    ∃ w s p, TubeTest (products g b b b) P w s p := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Rows g b) (β := Fin r)
    (by simpa [Rows] using hr)
  obtain ⟨k⟩ := Function.Embedding.nonempty_of_card_le
    (α := (Fin b ⊕ Fin b) ⊕ Bool) (β := Fin d) (by simpa using hd)
  obtain ⟨a,ah⟩ := labels (C := (Fin g × Fin b × Bool) ⊕ Fin l) (g := g)
    (c := c) (by simpa using hc)
  let H := Finset.univ.image (fun j : Fin l => a (.inr (.inr j)))
  have hcard : H.card = l := by
    unfold H
    rw [Finset.card_image_of_injective _ (by intro i j hij; simpa using hij)]
    simp
  let q : Rows g b → (Fin b ⊕ Fin b) ⊕ Bool → Wire (Products g b b b) := routeQ rowQ
  let w := routeC (g := g) (l := l) (B := Fin b × Bool) dualC
  let W := layout e a k q w
  let speed : Data (Batch r c d) := shiftSpeeds a (k (.inr false)) dualShift
  let anch := fun i : Rows g b => a (.inl i.1)
  let owner := fun j : Entries g b b => (j.1,j.2.1)
  let ch := fun (j : Entries g b b) y => a (.inr (.inl (j.1,j.2.2,y)))
  refine ⟨flipWires rev W,flipBatch rev speed,?_⟩
  apply margins _ hp W speed e anch owner ch H hcard (by simp [anch,H]) (by simp [ch,H])
  · rintro ⟨t,i⟩ j hj
    obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hj
    change similarity (packed e a k q w _) _ _ < similarity (packed e a k q w _) _ _
    unfold anch
    rw [packed_score,packed_score]
    exact (own_score ..).trans_lt ((route_upper t).trans_eq (high_score ..).symm)
  · rintro ⟨t,i⟩ j hj hne hnot
    change similarity (packed e a k q w _) _ _ < similarity (packed e a k q w _) _ _
    unfold anch
    rw [packed_score]
    have ho := own_score (l := l) (rowQ (n := b) (b := b)) dualC t i t
      (Sum.elim (0 : Data (Factors g b b b)) (0 : Data (Entries g b b)))
    apply lt_of_lt_of_eq _ ho.symm
    by_cases ht : j ∈ range a
    · obtain ⟨y,rfl⟩ := ht
      rw [packed_score]
      rcases y with v|(⟨v,j,s⟩|h)
      · apply lt_of_eq_of_lt (own_score (l := l) rowQ dualC t i v _)
        exact route_unique (by intro he; subst v; exact hne rfl)
      · apply lt_of_eq_of_lt (other_score (l := l) rowQ dualC t i v (j,s) _)
        rw [dual_zero,zero_add]
        apply route_unique
        intro he; subst v
        exact hnot ⟨(t,i,j),s,rfl,rfl⟩
      · exact (hj (Finset.mem_image_of_mem _ (Finset.mem_univ h))).elim
    · rw [packed_zero _ _ _ _ _ _ _ _ ht]
      exact route_positive _
  · rintro u z t ⟨v,i,j⟩ y
    let x := packed e a k q w (Sum.elim u z)
    have hu : x (.inl (e (v,i),k (.inr false))) = 1 := by
      simp [x,packed,layout,padding,e.injective.extend_apply,k.injective.extend_apply,q,
        routeQ,Wire.read]
    change similarity (x + t • speed) (e (v,i)) (a (.inr (.inl (v,j,y)))) -
      similarity (x + t • speed) (e (v,i)) (a (.inl v)) = _
    rw [shifted_similarity _ _ _ _ _ _ _ hu,shifted_similarity _ _ _ _ _ _ _ hu]
    rw [packed_score,packed_score]
    change duel (q (v,i)) (w (.inr (.inl (v,j,y)))) _ + t * (-2) -
      (duel (q (v,i)) (w (.inl v)) _ + t * 0) = _
    rw [other_score,own_score,dual_score]
    ring

theorem dense_grouped [Fintype Y] (wilkie : Wilkie)
    {P : Data (Batch r c d) → Data Y} (hp : Target P l rev)
    {D : Set (Data (Batch r c d))} (hdense : Dense D)
    {tree : ArithmeticDecisionTree (Batch r c d) 0} (hs : Solves tree D P)
    {s : ℕ} (hw : Within tree D ArithmeticPath.work s)
    (hr : g*b ≤ r) (hc : g + (g*(b*2) + l) ≤ c) (hd : b+b+2 ≤ d) :
    Border (products g b b b) (12*s) := by
  obtain ⟨w,v,p,h⟩ := dense_game hp hr hc hd
  exact tube_lower wilkie hdense hs hp.1 hw h

end MatrixComplexity.BatchedTop1
