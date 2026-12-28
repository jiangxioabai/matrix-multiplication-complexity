import MatrixComplexityLean.TopDenseGame
import MatrixComplexityLean.TopGroups
import MatrixComplexityLean.TopMixed
import MatrixComplexityLean.TopLogBound
import MatrixComplexityLean.TopSorting

/-! # Finite-size instances and mixed charges -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


open DeltaRule AsymptoticCosts

variable {n d k l s c r b m : ℕ} {rev rat : Bool}

def Task (P : Data (Batch n n d) → Data Y) :=
  ∃ l rev, 2*l ≤ n ∧ Target P l rev

theorem task_predict (n d : ℕ) [NeZero n] :
    Task (predict (r := n) (c := n) (d := d)) :=
  ⟨0,false,Nat.zero_le _,target_predict ..⟩

theorem task_ordered (d : ℕ) (hk : k ≤ n) (hp : 0 < k) :
    Task (ordering (r := n) (d := d) hk) :=
  ⟨0,false,Nat.zero_le _,target_ordering n d hk hp⟩

theorem task_unordered {F : Data (Batch n n d) → Data Y} (h : Unordered F k)
    (hp : 0 < k) (hk : k < n) : Task F := by
  cases k with
  | zero => omega
  | succ k =>
    by_cases he : 2*k ≤ n
    · exact ⟨k,false,he,target_small h⟩
    · exact ⟨n-(k+1)-1,true,by omega,target_large h (by omega)⟩

theorem rational_path {F : Data (Batch n n d) → Data Y} (hf : Task F)
    {tree : ArithmeticDecisionTree (Batch n n d) 0}
    (ht : IsRationalDecisionTree tree) (hs : Solves tree univ F)
    (hd : 32 ≤ d) (hn : d ≤ n) :
    ∃ P ∈ tree.paths .empty [], ∃ x, P.realized x ∧
      n*d ≤ 512*comparisons P ∧ charge n d ≤ factor*2*nonlinear P := by
  obtain ⟨b,g,p⟩ := packing hd hn
  obtain ⟨l,rev,hl,h⟩ := hf
  have hw := p.width
  obtain ⟨P,hp,x,hx,ht',hb⟩ := rational_grouped ht hs h p.rows (p.labels_single hl) (by omega)
  exact ⟨P,hp,x,hx,p.tests.trans (Nat.mul_le_mul_left _ ht'),by simpa using group_cost p hb⟩

theorem preprocessing_path [NeZero n] {tree : ArithmeticDecisionTree (Batch n n d) 0}
    (ht : IsRationalDecisionTree tree) (hs : Solves tree univ predict)
    (hd : 32 ≤ d) (hn : d ≤ n) :
    ∃ P ∈ tree.paths .empty [], ∃ x, P.realized x ∧
      n*d ≤ 512*comparisons P ∧ charge n d ≤ factor*2*mixed P := by
  obtain ⟨b,g,p⟩ := packing hd hn
  have hh := p.labels_single (l := 0) (by simp)
  obtain ⟨P,hp,x,hx,ht',hb⟩ := separate_preprocessing ht hs p.rows (by simpa) p.width
  exact ⟨P,hp,x,hx,p.tests.trans (Nat.mul_le_mul_left _ ht'),by simpa using group_cost p hb⟩

theorem dense_cost [Fintype Y] (wilkie : Wilkie)
    {F : Data (Batch n n d) → Data Y} (hf : Task F)
    {D : Set (Data (Batch n n d))} (hD : Dense D) (h : Fits rat D F s c)
    (hd : 32 ≤ d) (hn : d ≤ n) :
    charge n d ≤ factor*12*s := by
  obtain ⟨b,g,p⟩ := packing hd hn
  obtain ⟨l,rev,hl,hf⟩ := hf
  obtain ⟨tree,_,hs,hw,_⟩ := h
  have hm := p.width
  simpa using group_cost p (dense_grouped wilkie hf hD hs hw
    p.rows (p.labels _ hl) (by omega))

theorem square_bounds [NeZero n] (hn : 4 ≤ n) :
    ((n/2:ℕ):ℝ)^ω/2 + ((n/2:ℕ):ℝ)^2 ≤
      (workMin true univ (predict (r := n) (c := n) (d := n)):ℝ) ∧
    workMin true univ (predict (r := n) (c := n) (d := n)) ≤ rectWork n n n+n*(n-1) := by
  have hu := (scan_upper true n n n univ).fits
  refine ⟨?_,hu.work_le⟩
  obtain ⟨a,T,ht,hs,hw,_⟩ := work_attained hu
  obtain ⟨P,hp,x,hx,hc,hb⟩ := rational_square hn T (ht rfl) hs
  have h1 := schonhage (by decide) (by omega) hb
  push_cast at h1
  have h2 := hw P hp x trivial hx
  have h3 : nonlinear P + (n/2)^2 ≤ workMin true univ
      (predict (r := n) (c := n) (d := n)) :=
    (Nat.add_le_add P.program.nonlinear_le_work hc).trans h2
  have h4 := Nat.cast_le (α := ℝ) |>.mpr h3
  rw [Nat.cast_add,Nat.cast_pow] at h4
  linarith

theorem rational_tests {F : Data (Batch n n d) → Data Y} (hf : Task F)
    (h : Fits true univ F s c) (hd : 32 ≤ d) (hn : d ≤ n) :
    n*d ≤ 512*c ∧ charge n d ≤ factor*2*s := by
  obtain ⟨T,ht,hs,hw,hc⟩ := h
  obtain ⟨P,hp,x,hx,ha,hb⟩ := rational_path hf (ht rfl) hs hd hn
  have h0 : nonlinear P ≤ s :=
    P.program.nonlinear_le_work.trans ((Nat.le_add_right ..).trans (hw _ hp _ trivial hx))
  exact ⟨ha.trans (Nat.mul_le_mul_left _ (hc _ hp _ trivial hx)),hb.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h0) (by have := factor_pos; positivity))⟩

theorem graph_cost (wilkie : Wilkie)
    (tree : ArithmeticDecisionTree (Products 1 n n n) 0)
    (D : Set (Data (Products 1 n n n))) (hd : Patch (products 1 n n n) D)
    (hc : ∀ u z, Sum.elim u z ∈ D →
      (tree.accepts .empty (Sum.elim u z) ↔ z = joinedValue (products 1 n n n) u))
    (hn : 2 ≤ n) (h : Within tree D ArithmeticPath.work s) : (n:ℝ)^ω ≤ 6*s := by
  obtain ⟨P,hp,x,hx,hr,hb⟩ := graph_verification wilkie _ tree D hd hc
  have h0 : nonlinear P ≤ s :=
    P.program.nonlinear_le_work.trans ((Nat.le_add_right ..).trans (h _ hp _ hx hr))
  have ht := schonhage (by decide) hn hb
  push_cast at ht
  simpa using ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h0) (by norm_num))

theorem unequal_cost (wilkie : Wilkie)
    {a e f : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (hf : 0 ≤ f)
    [NeZero c] (h : Fits rat univ (predict (r := r) (c := c) (d := d)) s l)
    (hn : 1 < n) (hr : ⌈(n:ℝ)^a⌉₊ ≤ r) (hc : 1 + ⌈(n:ℝ)^f⌉₊ ≤ c)
    (hd : ⌈(n:ℝ)^e⌉₊ + min ⌈(n:ℝ)^a⌉₊ ⌈(n:ℝ)^f⌉₊ ≤ d) :
    (n:ℝ)^rankOmega a e f ≤ 12*s := by
  obtain ⟨T,_,hs,hw,_⟩ := h
  obtain ⟨w,p,D,_,ho,hz,hh⟩ := rectangular_scheme (target_predict ..) hr hc hd
  obtain ⟨P,hp,Q,hq,x,y,hx,hy,hb⟩ := opposite_calls wilkie
    (products 1 _ _ _) hs (predict_finite ..) w p D ho hz hh
  have h0 : nonlinear P ≤ s :=
    P.program.nonlinear_le_work.trans ((Nat.le_add_right ..).trans (hw _ hp _ trivial hx))
  have h1 : nonlinear Q ≤ s :=
    Q.program.nonlinear_le_work.trans ((Nat.le_add_right ..).trans (hw _ hq _ trivial hy))
  apply (border_finite ha he hf hn hb (Nat.le_ceil _) (Nat.le_ceil _) (Nat.le_ceil _)).trans
  exact_mod_cast (show 6*(nonlinear P+nonlinear Q) ≤ 12*s by omega)

end MatrixComplexity.BatchedTop1
