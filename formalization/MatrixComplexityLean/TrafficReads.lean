import MatrixComplexityLean.TrafficProducts

/-! # Every essential coordinate must cross the slow memory interface -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {q : Task X O} {S R W : State X O}

theorem reads (h : Run q (initial X O) R t) :
    ∃ A : Set X, Small A t ∧ R.fast ⊆ Generated q.domain (coord '' A) ∧
      R.slow ⊆ range coord ∪ Generated q.domain (coord '' A) ∧
      ∀ i ∈ R.done, ∃ f ∈ Generated q.domain (coord '' A),
        ∀ x ∈ q.domain, f x = q.result x i := by
  induction h with
  | nil => exact ⟨∅,Small.empty _,empty_subset _,subset_union_left,by simp [initial]⟩
  | @snoc S _ s _ h g ih =>
    obtain ⟨A,ha,hf,hs,he⟩ := ih
    cases g with
    | drop hg => exact ⟨A,ha,hg.trans hf,hs,he⟩
    | gate g hi _ =>
      exact ⟨A,ha,hi.trans (insert_subset (Generated.gate g hf) hf),hs,he⟩
    | @store f P h _ e =>
      refine ⟨A,ha.mono Subset.rfl (Nat.le_succ _),hf,insert_subset (Or.inr (hf h)) hs,?_⟩
      rintro i (hi|hi)
      · exact he i hi
      · exact ⟨f,hf h,e i hi⟩
    | @read f _ h hi _ =>
      rcases hs h with ⟨i,rfl⟩|hg
      · have hu := Generated.weaken (U:=q.domain) (image_mono (f:=coord) (subset_insert i A))
        refine ⟨_,ha.insert i,hi.trans (insert_subset (Generated.base ⟨i,Or.inl rfl,rfl⟩)
          (hf.trans hu)),hs.trans (union_subset_union Subset.rfl hu),?_⟩
        intro j hj
        obtain ⟨f,hf,he⟩ := he _ hj
        exact ⟨f,hu hf,he⟩
      · exact ⟨A,ha.mono Subset.rfl (Nat.le_succ _),hi.trans (insert_subset hg hf),hs,he⟩

def EssentialAt (q : Task X O) (i : X) :=
  ∃ x ∈ q.domain, ∃ y ∈ q.domain, (∀ j, i ≠ j → x j = y j) ∧ ∃ a, q.result x a ≠ q.result y a

theorem essential_lower [Fintype X] (h : ComputesIO q T) (he : ∀ i, EssentialAt q i) :
    Fintype.card X ≤ T := by
  obtain ⟨S,t,hr,hd,ht⟩ := h
  obtain ⟨A,ha,_,_,hw⟩ := reads hr
  refine (Small.card (ha.mono ?_ ht))
  intro i _
  by_contra hi
  obtain ⟨x,hx,y,hy,hs,a,hne⟩ := he i
  obtain ⟨f,hf,he⟩ := hw a (by simp [hd])
  apply hne
  rw [← he x hx,← he y hy]
  apply hf (fun g => g x = g y)
  · rintro _ ⟨j,hj,rfl⟩
    exact hs j (fun e => hi (e ▸ hj))
  · intro B g hg hb
    have get {u} (hu : Available B u) : u x = u y := by
      rcases hu with hu|⟨c,rfl⟩
      · exact hb _ hu
      · rfl
    cases hg with
    | copy h => exact get h
    | add h l | sub h l | mul h l | div h l _ => simp [get h,get l]
    | exp h | log h _ => simp [get h]

open AttentionPrecision (att mean value)

def testInput (i j : Fin n) (u : Fin d) (a b : ℝ) : Data (Inputs n d) :=
  a • spike (qPort i u) + b • spike (kPort j u) + spike (vPort j)

theorem test_val (i j : Fin n) (u : Fin d) (a b : ℝ) :
    att (testInput i j u a b) i =
      Real.exp (a*b) / (Real.exp (a*b) + (n:ℝ) - 1) := by
  let x := testInput i j u a b
  have hs (p : Fin n) : score x i p = if j=p then a*b else 0 := by
    by_cases h : j=p
    · subst p; simp [x,testInput,spike,score,qPort,kPort,vPort,ite_mul,mul_ite]
    · simp [x,testInput,spike,score,qPort,kPort,vPort,h]
  have ht (p : Fin n) : Real.exp (score x i p) =
      (if j=p then Real.exp (a*b) - 1 else 0) + 1 := by
    by_cases h : j=p <;> simp [hs,h]
  change mean (score x i) (value x) = _
  rw [mean]
  congr 1
  · have he (p : Fin n) : value x p = if j=p then 1 else 0 := by
      simp [x,testInput,spike,qPort,kPort,vPort,value]
    simp [he,mul_ite,hs]
  · simp [ht,Finset.sum_add_distrib]
    <;> ring

theorem test_ne (hn : 2 ≤ n) :
    Real.exp 0 / (Real.exp 0 + (n:ℝ) - 1) ≠ Real.exp 1 / (Real.exp 1 + (n:ℝ) - 1) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have he := Real.one_lt_exp_iff.mpr (show (0:ℝ) < 1 by norm_num)
  rw [Real.exp_zero]
  intro h
  have h' := (div_eq_div_iff (by linarith) (by linarith)).mp h
  nlinarith

theorem attention_reads (hn : 2 ≤ n) (h : ComputesIO (attention n d M) T) :
    2*n*d+n ≤ T := by
  haveI : NeZero n := ⟨by omega⟩
  have he (a : Inputs n d) : EssentialAt (attention n d M) a := by
    rcases a with (⟨i,u⟩|⟨j,u⟩)|j
    · refine ⟨testInput i 0 u 0 1,mem_univ _,testInput i 0 u 1 1,mem_univ _,?_,i,?_⟩
      · intro k hk; simp [testInput,spike,show qPort i u ≠ k from hk]
      · change att _ _ ≠ att _ _
        simpa only [test_val,zero_mul,one_mul] using test_ne hn
    · refine ⟨testInput 0 j u 1 0,mem_univ _,testInput 0 j u 1 1,mem_univ _,?_,0,?_⟩
      · intro k hk; simp [testInput,spike,show kPort j u ≠ k from hk]
      · change att _ _ ≠ att _ _
        simpa only [test_val,one_mul] using test_ne hn
    · refine ⟨0,mem_univ _,spike (vPort j),mem_univ _,?_,0,?_⟩
      · intro k hk; simp [spike,show vPort j ≠ k from hk]
      · change att _ _ ≠ att _ _
        simp [att,mean,value,score,spike,vPort,qPort,NeZero.ne n,Ne.symm (NeZero.ne n)]
        exact_mod_cast Ne.symm (NeZero.ne n)
  simpa [Inputs,Rows,two_mul,add_mul] using essential_lower h he

end MatrixComplexity.Communication
