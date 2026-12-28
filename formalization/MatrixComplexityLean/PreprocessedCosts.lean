import MatrixComplexityLean.PreprocessedAttentionUpper
import MatrixComplexityLean.PreprocessedLocalBound
import MatrixComplexityLean.WeightedProductWork

/-! # Exact preprocessing and single-row costs, including the last addition -/

noncomputable section

namespace MatrixComplexity.PreprocessedAttention

open Set CircuitWork ArithmeticFormula MatrixProductVerification.ReverseCompiler
  Tame Functional MatrixProductVerification MeasureTheory DeltaRule
open scoped Matrix

variable {b n d s : ℕ} {k : Keys n d} {v : Fin (n+1) → ℝ}

def productCost (b d n : ℕ) :=
  sInf {s | DF (matrixMap (Fin b) (Fin d) (Fin n)) s}

def cacheCost (b : ℕ) (k : Keys n d) (v : Fin (n+1) → ℝ) :=
  sInf {s | EAC univ (answer b k v) s}

theorem product_spec (b d n : ℕ) :
    DF (matrixMap (Fin b) (Fin d) (Fin n)) (productCost b d n) :=
  csInf_mem (s := {s | DF (matrixMap (Fin b) (Fin d) (Fin n)) s})
    ⟨_,(naiveProvides b d n).get (by simp) (by simp) (by simp)⟩

theorem specialized_scores (b : ℕ) (k : Keys n d) :
    DF (differences b k) (productCost b (d+1) n) := by
  let port : ProductIn (Fin b) (Fin (d+1)) (Fin n) → Formula (QPort b d) :=
    Sum.elim Formula.read (fun j => .scalar (referenceKeyDifferences (keyMatrix k) j.1 j.2))
  have h : DF (fun (x : Query b d) i => (port i).value x) 0 := by
    have hz (i) : (port i).operations = 0 := by cases i <;> rfl
    simpa only [hz,Finset.sum_const_zero] using df_formula port
  have hh := h.thenDo (product_spec b (d+1) n)
  rw [zero_add] at hh
  apply hh.congr
  intro x o
  rw [differences,Matrix.mul_apply]
  rfl

theorem finish_scores (k : Keys n d) (v : Fin (n+1) → ℝ) (h : DF (differences b k) s) :
    EAC univ (answer b k v) (s + 4*b*n + b) := by
  obtain ⟨c,hc,_,he⟩ := h
  let terms (i : Fin b) := List.ofFn fun j : Fin n => ((i,j),v j.succ)
  let C := finishCachedRows c (v 0) b terms
  obtain ⟨_,hv,hw,hr⟩ := finishCachedRows_spec c (v 0) b n terms (by simp [terms])
  refine ⟨C.view Sum.inl,?_,by simp,?_⟩
  · rw [Code.arithmeticCount_view,show C.arithmeticCount = _ from hw]
    exact (Nat.add_le_add_right hc _).trans_eq (by ring)
  · intro x _
    refine ⟨hr x (he x trivial).1,?_⟩
    funext i
    refine (hv x i).trans ?_
    rw [(he x trivial).2]
    apply Eq.trans _ (batched_referenceReadout_correct (queries x) (keyMatrix k) v i)
    simp only [terms,cachedRowReadout,referenceReadout,List.map_ofFn,List.sum_ofFn,
      Function.comp_apply,differences]
    simp only [mul_comm]

theorem cache_spec (b : ℕ) (k : Keys n d) (v : Fin (n+1) → ℝ) :
    EAC univ (answer b k v) (cacheCost b k v) :=
  csInf_mem (s := {s | EAC univ (answer b k v) s})
    ⟨_,finish_scores k v (specialized_scores b k)⟩

theorem cacheCost_le (h : EAC univ (answer b k v) s) : cacheCost b k v ≤ s :=
  csInf_le (s := {s | EAC univ (answer b k v) s}) (OrderBot.bddBelow _) h

/-- Theorem 2.2, upper bound, for arbitrary keys and values. -/
theorem cache_upper (b : ℕ) (k : Keys n d) (v : Fin (n+1) → ℝ) :
    cacheCost b k v ≤ productCost b (d+1) n + 4*b*n + b :=
  cacheCost_le (finish_scores k v (specialized_scores b k))

private def dotFormula {I : Type} : (d : ℕ) → (Fin (d+1) → I) → (Fin (d+1) → I) → Formula I
  | 0,a,c => .binary .mul (.read (a 0)) (.read (c 0))
  | d+1,a,c => .binary .add (.binary .mul (.read (a 0)) (.read (c 0)))
      (dotFormula d (fun i => a i.succ) (fun i => c i.succ))

private theorem dot_value {I : Type} (d : ℕ) (a c : Fin (d+1) → I) (x : Data I) :
    (dotFormula d a c).value x = ∑ i, x (a i) * x (c i) := by
  induction d with
  | zero => simp [dotFormula, Formula.value,Operation.value]
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    simp only [dotFormula,Formula.value,Operation.value,ih]

private theorem dot_count {I : Type} (d : ℕ) (a c : Fin (d+1) → I) :
    (dotFormula d a c).operations = 2*d+1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [dotFormula,Formula.operations,ih]; omega

theorem direct_product (b d n : ℕ) : productCost b (d+1) n ≤ b*n*(2*d+1) := by
  apply csInf_le (s := {s | DF (matrixMap (Fin b) (Fin (d+1)) (Fin n)) s}) (OrderBot.bddBelow _)
  let f (p : Fin b × Fin n) : Formula (ProductIn (Fin b) (Fin (d+1)) (Fin n)) :=
    dotFormula d (fun i => .inl (p.1,i)) (fun i => .inr (i,p.2))
  have h := df_formula_bound (f:=matrixMap (Fin b) (Fin (d+1)) (Fin n)) f
    (fun x p => dot_value _ _ _ _) (fun p => (dot_count d _ _).le)
  simpa only [Set.mem_setOf_eq,Fintype.card_prod,Fintype.card_fin] using h

theorem single_query_upper (k : Keys n d) (v : Fin (n+1) → ℝ) :
    cacheCost 1 k v ≤ (2*(d+1)+3)*n+1 := by
  refine (cache_upper 1 k v).trans ?_
  have h := direct_product 1 d n
  nlinarith

theorem LocalLower.single {k : Keys n d} (h : LocalLower k 1)
    (v : Fin (n+1) → ℝ) (hv : ∃ i j, v i ≠ v j) :
    (d+1)*n ≤ 2*cacheCost 1 k v := by
  have hl := h v hv univ isOpen_univ univ_nonempty _ (cache_spec 1 k v)
  exact (cardinal_leftInputs_le_rank (show 0 < 1 by decide)
    (rotateRectangularCoefficients (rectRank_spec _ _ _).some)).trans hl

/-- Corollary 2.4. Multiplying the lower inequality by two keeps
the sharp half factor without integer truncation. -/
theorem single_query (wilkie : Wilkie)
    (n d : ℕ) :
    ∀ᵐ k : Keys n d, ∀ v : Fin (n+1) → ℝ, (∃ i j, v i ≠ v j) →
      (d+1)*n ≤ 2*cacheCost 1 k v ∧ cacheCost 1 k v ≤ (2*(d+1)+3)*n+1 := by
  obtain ⟨Z,hz,hl⟩ := uniform_local_lower wilkie n d
  filter_upwards [show ∀ᵐ k : Keys n d, k ∉ Z from ae_iff.mpr (by simpa using hz)] with k hk
  exact fun v hv => ⟨(hl k hk 1).single v hv,single_query_upper k v⟩

end MatrixComplexity.PreprocessedAttention
