import MatrixComplexityLean.TopThreshold
import MatrixComplexityLean.TopSplit

/-! # Query and candidate thresholds in disjoint coordinate blocks -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]

variable {g m n b r c d l : ℕ} {rev : Bool} {F V B : Type} [Fintype F] [Fintype V] [Fintype B]

def sideOf : Batch r c d → Bool := Sum.elim (fun _ => true) (fun _ => false)

abbrev SplitMatrices (g b : ℕ) := Split (Entries g b b) (Entries g b b) (Entries g b b)

def splitQ (p : Rows g b) : Fin b ⊕ Fin b ⊕ Fin b → Wire (SplitMatrices g b) :=
  Sum.elim (fun k => .take (.inl (.inl (.inl (p.1,p.2,k)))))
    (Sum.elim (fun j => .take (.inl (.inr (p.1,p.2,j))))
      (fun i => .fixed (if i = p.2 then -1 else 0)))

def splitC (p : Fin g × Fin b) : Fin b ⊕ Fin b ⊕ Fin b → Wire (SplitMatrices g b) :=
  Sum.elim (fun k => .take (.inl (.inl (.inr (p.1,k,p.2)))))
    (Sum.elim (fun j => .fixed (if j = p.2 then -1 else 0))
      (fun i => .take (.inr (p.1,i,p.2))))

theorem split_score (t : Fin g) (i j : Fin b) (u : Data (Products g b b b))
    (z : Data (Entries g b b)) :
    duel (splitQ (t,i)) (splitC (t,j)) (Sum.elim u z) =
      threshold (products g b b b) u (t,i,j) - z (t,i,j) := by
  simp [duel,Fintype.sum_sum_type,splitQ,splitC,Wire.read,threshold,
    products_apply,ite_mul,mul_ite,sub_eq_add_neg,add_assoc]

theorem pad_slope {R : Type} (e : R ↪ Fin r) (k : F ↪ Fin d)
    (q : R → F → Wire V) (v : Data V)
    (h : ∀ i j, Wire.slope v (q i j) = 0) (t : Fin r × Fin d) :
    Wire.slope v (padding e k q t) = 0 := by
  by_cases hi : t.1 ∈ range e
  · obtain ⟨i,hi⟩ := hi
    simp only [padding,← hi,e.injective.extend_apply]
    by_cases hj : t.2 ∈ range k
    · obtain ⟨j,hj⟩ := hj
      rw [← hj,k.injective.extend_apply,h]
    · rw [Function.extend_apply' _ _ _ hj]; rfl
  · rw [padding,Function.extend_apply' _ _ _ hi]; rfl

theorem split_layout (e : Rows g b ↪ Fin r) (a : Label g (Fin b) 0 ↪ Fin c)
    (k : ((Fin b ⊕ Fin b ⊕ Fin b) ⊕ Bool) ↪ Fin d) :
    Separated sideOf (layout e a k (routeQ splitQ) (routeC splitC)) := by
  intro T q x
  rcases x with x|x
  · refine ⟨by simp [sideOf],fun _ j => pad_slope e k _ _ ?_ x⟩
    rintro i ((u|v|w)|s)
    all_goals simp [routeQ,splitQ,wDir,vDir,rightDir,Pi.single_apply,Wire.slope]
  · refine ⟨fun _ i => pad_slope a k _ _ ?_ x,by simp [sideOf]⟩
    rintro (v|y|z) ((k'|m'|j)|s)
    all_goals simp [routeC,splitC,qDir,uDir,tangentLeft,leftDir,Pi.single_apply,Wire.slope]

theorem split_scheme [NeZero c] (hr : g*b ≤ r)
    (hc : g + g*b ≤ c) (hd : b + (b+b) + 2 ≤ d) :
    Scheme (predict (r := r) (c := c) (d := d)) (threshold (products g b b b))
      (Separated sideOf) := by
  exact routed (target_predict r c d) _ splitQ splitC hr (by simpa using hc)
    (by simpa using hd)
    (by intros; simp [duel,Fintype.sum_sum_type,splitQ,splitC,Wire.read])
    split_score split_layout

end MatrixComplexity.BatchedTop1
