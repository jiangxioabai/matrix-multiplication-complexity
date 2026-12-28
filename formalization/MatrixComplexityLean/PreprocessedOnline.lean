import MatrixComplexityLean.RegularCells
import MatrixComplexityLean.PreprocessedGlobalLocus
import MatrixComplexityLean.PreprocessedCosts

/-!
# Stateful online evaluation

A complete past is available for free. Even the next branch may be
chosen by an arbitrary function of the new input, as long as the set
of possible arithmetic paths at a fixed past is countable. Thus the
lower bound covers every finite comparison program and comparison
lookups. An optional nonnegative comparison bill is included.
-/

noncomputable section

namespace MatrixComplexity.PreprocessedAttention

open Set CircuitWork MatrixProductVerification ReverseCompiler AnalyticRank
  Tame Functional MeasureTheory FirstOrder DeltaRule

variable {d n T : ℕ} {k : Keys n d} {v : Fin (n+1) → ℝ}

abbrev RoundCode (d : ℕ) := Code (QPort 1 d) (Fin 1)
abbrev Past (d : ℕ) := List (Query 1 d)

structure Online (k : Keys n d) (v : Fin (n+1) → ℝ) where
  path : Past d → Query 1 d → RoundCode d
  extra : Past d → Query 1 d → ℕ
  correct : ∀ h q, (path h q).RegularAt q ∧ (path h q).value q = answer 1 k v q

def Online.fixed (P : Online k v) : Prop := ∀ h q r, P.path h q = P.path h r
def Online.branches (P : Online k v) : Prop := ∀ h, (range (P.path h)).Countable

def Online.charge (P : Online k v) (h : Past d) (q : Query 1 d) :=
  (P.path h q).arithmeticCount + P.extra h q

def Online.bill (P : Online k v) (h : Past d) : (T : ℕ) → (Fin T → Query 1 d) → ℕ
  | 0, _ => 0
  | m+1, q => P.charge h (q 0) + P.bill (q 0 :: h) m (fun i => q i.succ)

theorem Online.fixed_step (P : Online k v) (hf : P.fixed) (h : Past d) (q : Query 1 d) :
    cacheCost 1 k v ≤ P.charge h q := by
  apply cacheCost_le
  refine ⟨P.path h q,Nat.le_add_right _ _,by simp,?_⟩
  intro z _
  rw [hf h q z]
  exact P.correct _ _

theorem Online.fixed_bill (P : Online k v) (hf : P.fixed)
    (h : Past d) (T : ℕ) (q : Fin T → Query 1 d) :
    T * cacheCost 1 k v ≤ P.bill h T q := by
  induction T generalizing h with
  | zero => simp [Online.bill]
  | succ t ih =>
    rw [Online.bill,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (P.fixed_step hf _ _) (ih _ _)

/-- A single optimum can be used at every past with no comparisons. -/
theorem repeat_optimum (k : Keys n d) (v : Fin (n+1) → ℝ) :
    ∃ P : Online k v, P.fixed ∧ P.branches ∧
      ∀ (h : Past d) (T : ℕ) q, P.bill h T q = T * cacheCost 1 k v := by
  obtain ⟨c,hc,_,he⟩ := cache_spec 1 k v
  let P : Online k v := ⟨fun _ _ => c,fun _ _ => 0,fun _ q => he q trivial⟩
  have hf : P.fixed := fun _ _ _ => rfl
  refine ⟨P,hf,fun _ => (countable_singleton c).mono (by rintro _ ⟨q,rfl⟩; rfl),?_⟩
  intro h t q
  apply le_antisymm _ (P.fixed_bill hf h t q)
  induction t generalizing h with
  | zero => simp [Online.bill]
  | succ t ih =>
    rw [Online.bill,Nat.succ_mul,add_comm (t*_)]
    exact Nat.add_le_add (show c.arithmeticCount+0 ≤ _ by simpa) (ih _ _)

def onlineCost (k : Keys n d) (v : Fin (n+1) → ℝ) (T : ℕ) (branching : Bool) :=
  sInf {s : ℕ | ∃ P : Online k v, (if branching then P.branches else P.fixed) ∧
    ∀ q, P.bill [] T q ≤ s}

theorem online_mem (k : Keys n d) (v : Fin (n+1) → ℝ) (T : ℕ) (branching : Bool) :
    ∃ P : Online k v, (if branching then P.branches else P.fixed) ∧
      ∀ q, P.bill [] T q ≤ onlineCost k v T branching := by
  apply csInf_mem (s := {s : ℕ | ∃ P : Online k v,
    (if branching then P.branches else P.fixed) ∧ ∀ q, P.bill [] T q ≤ s})
  obtain ⟨P,hf,hb,h⟩ := repeat_optimum k v
  exact ⟨T*cacheCost 1 k v,P,by cases branching <;> assumption,fun _ => (h _ _ _).le⟩

theorem online_upper (k : Keys n d) (v : Fin (n+1) → ℝ) (T : ℕ) (branching : Bool) :
    onlineCost k v T branching ≤ T * cacheCost 1 k v := by
  obtain ⟨P,hf,hb,h⟩ := repeat_optimum k v
  exact csInf_le (s := {s : ℕ | ∃ P : Online k v, (if branching then P.branches else P.fixed) ∧
    ∀ q, P.bill [] T q ≤ s}) (OrderBot.bddBelow _)
      ⟨P,by cases branching <;> assumption,fun _ => (h _ _ _).le⟩

/-- Theorem 6.1, the exact optimum, including constant value vectors. -/
theorem online_exact (k : Keys n d) (v : Fin (n+1) → ℝ) (T : ℕ) :
    onlineCost k v T false = T * cacheCost 1 k v := by
  obtain ⟨P,hp,h⟩ := online_mem k v T false
  exact le_antisymm (online_upper k v T false) ((P.fixed_bill hp [] T 0).trans (h _))

def agrees (k : Keys n d) (v : Fin (n+1) → ℝ) (c : RoundCode d) :=
  {q | c.RegularAt q ∧ c.value q = answer 1 k v q}

theorem agrees_form {L : Language.{0,0}} [L.Structure ℝ] (F : ExpField L)
    (k : Keys n d) (v : Fin (n+1) → ℝ) (c : RoundCode d) (hne : (agrees k v c).Nonempty) :
    Definable univ L (agrees k v c) := by
  obtain ⟨q,hq,_⟩ := hne
  obtain ⟨P,hP⟩ := exists_source_of_standardRegularAt c.program q hq
  have hi : DefinableMap L univ (id : Query 1 d → Query 1 d) := fun _ => DefinableFun.proj L
  have hv := readout_def F 1 n d (fun _ : Query 1 d => Sum.elim k v) id
    (fun _ => L.definableFun_const _ (mem_univ _)) hi
  have he := Form.and (source_regular F P hi)
    (Form.all fun i => Form.eq (source_def F P hi (c.port i)) (hv i))
  apply he.iff_of
  intro z
  rw [hP]
  exact and_congr_right fun _ => funext_iff.symm

theorem Online.hard_step (P : Online k v) (hb : P.branches)
    (wilkie : Wilkie)
    (hl : LocalLower k 1) (hv : ∃ i j, v i ≠ v j) (h : Past d) :
    ∃ q, (d+1)*n ≤ 2 * P.charge h q := by
  obtain ⟨L,inst,F,om⟩ := wilkie
  have hh : ∃ c ∈ range (P.path h), (interior (agrees k v c)).Nonempty := by
    by_contra! hn
    have hz : volume (⋃ c ∈ range (P.path h), agrees k v c) = 0 := by
      apply (measure_biUnion_null_iff (hb h)).mpr
      rintro c ⟨q,hq⟩
      subst c
      have hdef := agrees_form F k v _ ⟨q,P.correct h q⟩
      exact measure_mono_null subset_closure ((Tame.Regular.cells F om).small _ hdef
        (by simpa using hn (P.path h q) (mem_range_self _)))
    have hall : volume (univ : Set (Query 1 d)) = 0 :=
      measure_mono_null (fun z _ => mem_iUnion.mpr ⟨P.path h z,mem_iUnion.mpr
        ⟨mem_range_self z,P.correct h z⟩⟩) hz
    exact (isOpen_univ.measure_pos volume univ_nonempty).ne' hall
  obtain ⟨c,⟨q,rfl⟩,hne⟩ := hh
  refine ⟨q,?_⟩
  have hcost := hl v hv _ isOpen_interior hne (P.charge h q)
    ⟨P.path h q,Nat.le_add_right _ _,by simp,fun _ hz => (interior_subset (s:=agrees k v (P.path h q))) hz⟩
  exact (cardinal_leftInputs_le_rank (show 0 < 1 by decide)
    (rotateRectangularCoefficients (rectRank_spec _ _ _).some)).trans hcost

theorem Online.hard_sequence (P : Online k v) (hb : P.branches)
    (wilkie : Wilkie)
    (hl : LocalLower k 1) (hv : ∃ i j, v i ≠ v j) (T : ℕ) (h : Past d) :
    ∃ q, T*((d+1)*n) ≤ 2*P.bill h T q := by
  induction T generalizing h with
  | zero => exact ⟨0,by simp⟩
  | succ t ih =>
    obtain ⟨q,hq⟩ := P.hard_step hb wilkie hl hv h
    obtain ⟨z,hz⟩ := ih (q::h)
    refine ⟨Fin.cons q z,?_⟩
    simp only [Online.bill,Fin.cons_zero,Fin.cons_succ,Nat.succ_mul t]
    change t*((d+1)*n)+(d+1)*n ≤ 2*(P.charge h q+P.bill (q::h) t z)
    omega

/-- Theorem 6.1. The bounds apply to both models and all horizons
on a single full-measure set. The upper bound uses no comparisons. -/
theorem online_generic (wilkie : Wilkie)
    (n d : ℕ) (hn : 0 < n) :
    ∀ᵐ k : Keys n d, ∀ v : Fin (n+1) → ℝ, (∃ i j, v i ≠ v j) →
      ∀ T : ℕ, ∀ branching : Bool,
        T*((d+1)*(n+1)) ≤ 4*onlineCost k v T branching ∧
          onlineCost k v T branching ≤ 5*(T*((d+1)*(n+1))) := by
  obtain ⟨Z,hz,h⟩ := uniform_local_lower wilkie n d
  filter_upwards [show ∀ᵐ k : Keys n d, k ∉ Z from ae_iff.mpr (by simpa using hz)] with k hk
  intro v hv t b
  constructor
  · have hL : t*((d+1)*n) ≤ 2*onlineCost k v t b := by
      cases b with
      | false =>
        rw [online_exact,mul_left_comm 2]
        exact Nat.mul_le_mul_left _ ((h k hk 1).single v hv)
      | true =>
        obtain ⟨P,hp,hc⟩ := online_mem k v t true
        obtain ⟨q,hq⟩ := P.hard_sequence hp wilkie (h k hk 1) hv t []
        exact hq.trans (Nat.mul_le_mul_left 2 (hc q))
    have h₁ := Nat.mul_le_mul_left (d+1) (show n+1 ≤ 2*n by omega)
    have h₂ := Nat.mul_le_mul_left t h₁
    nlinarith
  · apply (online_upper k v t b).trans
    rw [mul_left_comm 5]
    exact Nat.mul_le_mul_left _ ((single_query_upper _ _).trans (by nlinarith))

end MatrixComplexity.PreprocessedAttention
