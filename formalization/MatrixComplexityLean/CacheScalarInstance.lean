import MatrixComplexityLean.CacheSecondLayer
import MatrixComplexityLean.CacheQuadraticIndependence

/-! # A scalar channel embedded at every width -/

noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates
open CircuitWork Set Tame Functional

variable {n m d N k L s : ℕ} {arb tc : Bool}

def scalarLayer (f : Fin d) : ℕ → CacheLayer (Fin d)
  | 0 => ⟨routeChannel f f,routeChannel f f,1,1⟩
  | _ => ⟨-routeChannel f f,routeChannel f f,1,1⟩

def scalarBase (a : Vec (Fin n)) : Matrix (SplitRow m n) (Fin d) ℝ :=
  Matrix.of fun t _ => Sum.elim (fun _ => 0) a t

def table (f : Fin d) (a : Vec (Fin n)) (x : Vec (Fin m)) :=
  scalarBase a + (columnEdit f x : Matrix (SplitRow m n) (Fin d) ℝ)

@[simp] theorem table_left (f : Fin d) (a : Vec (Fin n)) (x : Vec (Fin m)) (i : Fin m) :
    table f a x (.inl i) f = x i := by simp [table,scalarBase,columnEdit]

@[simp] theorem table_right (f : Fin d) (a : Vec (Fin n)) (x : Vec (Fin m)) (i : Fin n) :
    table f a x (.inr i) f = a i := by simp [table,scalarBase,columnEdit]

def statePort (f : Fin d) (a : Vec (Fin n)) (x : Vec (Fin m)) (q : Fin L × SplitRow m n) :=
  states splitTime (scalarLayer f) (table f a x) q.1.val q.2 f

theorem scalar_update (h : UpdateBound L k N d arb tc s) (hm : m ≤ k) (hk : k ≤ N)
    (hn : m+n = N) (f : Fin d) (a : Vec (Fin n)) :
    TC univ (statePort (m:=m) (L:=L) f a) s := by
  have ht : Clock N (splitTime : SplitRow m n → ℕ) := hn ▸ split_clock m n
  obtain ⟨e,he⟩ := ht.first hk
  obtain ⟨u,hu,hu'⟩ := early_edits f hm e he
  obtain ⟨w,hw⟩ := (h splitTime e ht (Fintype.card_fin d) (.inr he)
    (scalarLayer f) (scalarBase a)).tc
  have hc := (Budget.of_df hu univ).thenDo hw
  simp only [zero_add] at hc
  refine ⟨_, (hc.view (fun q : Fin L × SplitRow m n => (q.1,true,q.2,f))).congr ?_⟩
  intro x q
  have hv (i) : (scalarLayer f i).value = 1 := by cases i <;> rfl
  simp only [updateMap,projection,if_true,hv,Matrix.mul_one,statePort,table,hu']

/-- Unnormalized scalar attention for the first layer. -/
def prevWeight (a : Vec (Fin n)) (i j : Fin n) :=
  if j.val ≤ i.val then Real.exp (a i * a j) else 0

def fixedDen (a : Vec (Fin n)) (i : Fin n) := ∑ j, prevWeight a i j
def fixedNum (a : Vec (Fin n)) (i : Fin n) := ∑ j, prevWeight a i j * a j

theorem fixedDen_pos (a : Vec (Fin n)) (i : Fin n) : 0 < fixedDen a i := by
  apply Finset.sum_pos' (fun j _ => by unfold prevWeight; split <;> positivity)
  exact ⟨i,Finset.mem_univ _,by simp [prevWeight,Real.exp_pos]⟩

theorem fixedNum_pos {a : Vec (Fin n)} (ha : ∀ j, 0 < a j) (i : Fin n) : 0 < fixedNum a i := by
  apply Finset.sum_pos' (fun j _ => mul_nonneg (by unfold prevWeight; split <;> positivity) (ha j).le)
  exact ⟨i,Finset.mem_univ _,mul_pos (by simp [prevWeight,Real.exp_pos]) (ha i)⟩

def logit (a : Vec (Fin n)) (i : Fin n) (j : Fin m) (x : Vec (Fin m)) := a i * x j

def firstMean (a : Vec (Fin n)) (i : Fin n) (x : Vec (Fin m)) :=
  (fixedNum a i + ∑ j, x j * Real.exp (logit a i j x)) /
  (fixedDen a i + ∑ j, Real.exp (logit a i j x))

def firstState (a : Vec (Fin n)) (i : Fin n) (x : Vec (Fin m)) := a i + firstMean a i x

theorem firstMean_den (a : Vec (Fin n)) (i : Fin n) (x : Vec (Fin m)) :
    0 < fixedDen a i + ∑ j, Real.exp (logit a i j x) :=
  add_pos_of_pos_of_nonneg (fixedDen_pos _ _) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem mean_zero_pos {a : Vec (Fin n)} (ha : ∀ j, 0 < a j) (i : Fin n) :
    0 < firstMean a i (0 : Vec (Fin m)) := by
  apply div_pos _ (firstMean_den _ _ _)
  simpa using fixedNum_pos ha i

theorem scalar_step {T : Type} [Fintype T] (time : T → ℕ) (f : Fin d) (l : ℕ)
    (Y : Matrix T (Fin d) ℝ) (i : T) :
    let M := maskedWeight time ((scalarLayer f l).scores Y) i
    (scalarLayer f l).hidden time Y i f =
      Y i f + (∑ j, M j * Y j f) / ∑ j, M j := by
  have hv : (scalarLayer f l).value = 1 := by cases l <;> rfl
  have ho : (scalarLayer f l).output = 1 := by cases l <;> rfl
  simp only [CacheLayer.hidden,hv,ho,Matrix.mul_one,Matrix.add_apply,Matrix.mul_apply,
    causalWeightMatrix,Matrix.of_apply,div_mul_eq_mul_div,Finset.sum_div]

theorem scalar_first (f : Fin d) (a : Vec (Fin n)) (x : Vec (Fin m)) (i : Fin n) :
    (scalarLayer f 0).hidden splitTime (table f a x) (.inr i) f = firstState a i x := by
  let M := maskedWeight splitTime ((scalarLayer f 0).scores (table f a x)) (.inr i)
  have hs (j) : (scalarLayer f 0).scores (table f a x) (.inr i) j =
      table f a x (.inr i) f * table f a x j f := routed_scores _ f f f _ _
  have he (j : Fin m) : M (.inl j) = Real.exp (logit a i j x) := by
    have h : splitTime (Sum.inl j : SplitRow m n) ≤ splitTime (Sum.inr i : SplitRow m n) := by
      simp [splitTime]; omega
    simp [M,maskedWeight,h,hs,logit]
  have hh (j : Fin n) : M (.inr j) = prevWeight a i j := by
    simp [M,maskedWeight,hs,splitTime,prevWeight]
  rw [scalar_step]
  change table f a x (.inr i) f + (∑ j, M j * table f a x j f) / ∑ j, M j = _
  simp only [Fintype.sum_sum_type,he,hh,table_left,table_right,firstState,firstMean,fixedNum,fixedDen]
  congr 2
  · rw [add_comm]; congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · exact add_comm _ _

theorem scalar_first_token (f : Fin d) (a : Vec (Fin n)) (x : Vec (Fin 1)) :
    (scalarLayer f 0).hidden splitTime (table f a x) (.inl 0) f = 2 * x 0 := by
  rw [scalar_step]
  simp [Fintype.sum_sum_type,maskedWeight,splitTime,Real.exp_ne_zero,two_mul]

end MatrixComplexity.TransformerCacheUpdates
