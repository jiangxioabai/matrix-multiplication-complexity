import MatrixComplexityLean.BatchedTop1TranslatedOrthantRank
import MatrixComplexityLean.VerificationRectangularLower
import MatrixComplexityLean.CircuitWork

/-! # Numerical register outputs and constant leaf labels for exact prediction -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]

/-- A constant label or one of the registers accumulated on this path. -/
abbrev Return (n : ℕ) := ℝ ⊕ Fin n

def returned (P : ArithmeticPath X) (x : Data X) (o : Return P.registers) : ℝ :=
  Sum.elim id (P.program.eval x) o

/-- All returning leaves are accepting leaves of the underlying finite
arithmetic tree. A path carries its own array of output labels or ports.
Unreachable rejecting leaves may be used outside the promise. -/
def Solves (T : ArithmeticDecisionTree X 0) (D : Set (Data X))
    (F : Data X → Data Y) : Prop :=
  (∀ x ∈ D, T.accepts .empty x) ∧
  ∀ P ∈ T.paths .empty [], ∃ o : Y → Return P.registers,
    ∀ x ∈ D, P.realized x → ∀ i, returned P x (o i) = F x i

def Within (T : ArithmeticDecisionTree X 0) (D : Set (Data X)) (f : ArithmeticPath X → ℕ)
    (s : ℕ) : Prop :=
  ∀ P ∈ T.paths .empty [], ∀ x ∈ D, P.realized x → f P ≤ s

def comparisons (P : ArithmeticPath X) := P.tests.length
def nonlinear (P : ArithmeticPath X) := P.program.nonlinearCount

def Fits (rational : Bool) (D : Set (Data X)) (F : Data X → Data Y) (s c : ℕ) : Prop :=
  ∃ T : ArithmeticDecisionTree X 0, (rational = true → IsRationalDecisionTree T) ∧
    Solves T D F ∧ Within T D ArithmeticPath.work s ∧ Within T D comparisons c

def workMin (rational : Bool) (D : Set (Data X)) (F : Data X → Data Y) :=
  sInf {s : ℕ | ∃ c, Fits rational D F s c}

def compareMin (rational : Bool) (D : Set (Data X)) (F : Data X → Data Y) :=
  sInf {c : ℕ | ∃ s, Fits rational D F s c}

def FiniteOutput (F : Data X → Data Y) : Prop :=
  ∃ C : Finset ℝ, ∀ x j, F x j ∈ C

theorem Solves.path {T : ArithmeticDecisionTree X 0} {D : Set (Data X)}
    {F : Data X → Data Y} (h : Solves T D F) {x : Data X} (hx : x ∈ D) :
    ∃ P ∈ T.paths .empty [], P.realized x :=
  (T.accepts_iff_exists_path .empty x []).mp ⟨h.1 x hx,by simp⟩

theorem Solves.finite_output {T : ArithmeticDecisionTree X 0} {D : Set (Data X)}
    {F : Data X → Data Y} (h : Solves T D F) {C : Finset ℝ} (hc : ∀ x j, F x j ∈ C)
    {P : ArithmeticPath X} (hp : P ∈ T.paths .empty []) {x z : Data X} (hx : x ∈ D)
    (hz : z ∈ D) (hu : P.realized x) (hv : P.realized z)
    (he : ∀ i, ∀ c ∈ C, P.program.eval x i = c → P.program.eval z i = c) :
    F x = F z := by
  obtain ⟨o,ho⟩ := h.2 P hp
  funext j
  have hi := ho _ hx hu j
  have hi' := ho _ hz hv j
  cases eq : o j with
  | inl a =>
    rw [eq] at hi hi'
    exact hi.symm.trans hi'
  | inr i =>
    rw [eq] at hi hi'
    exact (he i _ (hc x j) hi).symm.trans hi'

theorem Solves.orthant_tail [DecidableEq L] {T : ArithmeticDecisionTree X 0}
    {F : Data X → Data Y} (h : Solves T univ F) (hr : IsRationalDecisionTree T)
    (hfin : FiniteOutput F)
    (chart : X → MvPolynomial (L ⊕ A) ℝ) (corner : Data A → Data L)
    (claim : Data A → Data L → Data X) (pred : Data Y → Prop)
    (hchart : ∀ x s, polynomialInputValue chart (Sum.elim s x) = claim x (corner x + s))
    {U : Set (Data A)} (hU : IsOpen U) (hne : U.Nonempty)
    (region : Data A → Set (Data L))
    (hregion : ∀ x ∈ U, IsOpen (region x) ∧ corner x ∈ region x)
    (hcorrect : ∀ x ∈ U, ∀ z ∈ region x, pred (F (claim x z)) ↔ ∀ j, corner x j ≤ z j) :
    Nonempty (OperandOrthantPathTail T chart U) := by
  obtain ⟨C,hc⟩ := hfin
  refine translatedOrthant_register_tail T hr chart corner claim region hchart hU hne hregion C
    (fun _ _ _ _ _ => h.1 _ trivial) ?_
  intro x hx z hz v hv P hp hu hw he hz'
  have hf := h.finite_output hc hp (mem_univ _) (mem_univ _) hu hw he
  rw [← hcorrect x hx v hv,← hf,hcorrect x hx z hz]
  exact hz'

/-- The query rows and candidate rows have the same coordinate type. -/
abbrev Batch (r c d : ℕ) := (Fin r × Fin d) ⊕ (Fin c × Fin d)

variable {r c d : ℕ}

def similarity (x : Data (Batch r c d)) (i : Fin r) (j : Fin c) :=
  ∑ k : Fin d, x (.inl (i,k)) * x (.inr (j,k))

theorem similarity_continuous (i : Fin r) (j : Fin c) :
    Continuous (fun x : Data (Batch r c d) => similarity x i j) := by
  unfold similarity
  fun_prop

def best [NeZero c] (s : Data (Fin c)) :=
  (Finset.univ.filter fun j => s j = Finset.univ.sup' Finset.univ_nonempty s).min'
    (by
      obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty s
      exact ⟨i,Finset.mem_filter.mpr ⟨hi,he.symm⟩⟩)

theorem best_spec [NeZero c] (s : Data (Fin c)) : IsFirstMax s (best s) := by
  let B := Finset.univ.filter fun j => s j = Finset.univ.sup' Finset.univ_nonempty s
  have hi : best s ∈ B := Finset.min'_mem _ _
  have he := (Finset.mem_filter.mp hi).2
  intro i
  constructor
  · rw [he]; exact Finset.le_sup' _ (Finset.mem_univ i)
  · intro h
    exact Finset.min'_le B i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.trans he⟩)

theorem best_iff [NeZero c] (s : Data (Fin c)) (i : Fin c) :
    best s = i ↔ IsFirstMax s i := by
  refine ⟨fun h => h ▸ best_spec s,fun hi => ?_⟩
  have h := best_spec s
  have he := (h i).1.antisymm (hi _).1
  exact ((h i).2 he).antisymm ((hi _).2 he.symm)

def predict [NeZero c] (x : Data (Batch r c d)) (i : Fin r) : ℝ :=
  ((best (similarity x i)).val + 1 : ℕ)

theorem predict_finite (r c d : ℕ) [NeZero c] :
    FiniteOutput (predict (r := r) (c := c) (d := d)) := by
  classical
  exact ⟨Finset.univ.image (fun j : Fin c => ((j.val+1 : ℕ):ℝ)),fun _ _ =>
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

theorem predict_iff [NeZero c] (x : Data (Batch r c d)) (i : Fin r) (j : Fin c) :
    predict x i = ((j.val+1 : ℕ):ℝ) ↔ IsFirstMax (similarity x i) j := by
  rw [← best_iff,predict,Nat.cast_inj,Nat.add_right_cancel_iff,Fin.val_inj]

end MatrixComplexity.BatchedTop1
