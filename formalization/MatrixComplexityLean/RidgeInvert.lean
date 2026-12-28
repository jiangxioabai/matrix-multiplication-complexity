import MatrixComplexityLean.RidgeStage

/-! # Compiling an inverse on the full positive definite cone -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

open Matrix ArithmeticFormula

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {U : Set (Data X)} {s t m : ℕ}

def unpack (x : Data (I × J)) : Matrix I J ℝ := of fun i j => x (i,j)
def pack (A : Matrix I J ℝ) : Data (I × J) := fun i => A i.1 i.2

def pd (I : Type) : Set (Data (I × I)) := {x | (unpack x).PosDef}

def Inverts (I : Type) [Fintype I] [DecidableEq I] (s : ℕ) :=
  AC (pd I) (fun x => pack (unpack x)⁻¹) s

theorem hardwire [Fintype X] (f : Data X → Data I)
    (h : ∀ i, (∃ c, ∀ x, f x i = c) ∨ (∃ j, ∀ x, f x i = x j)) : DF f 0 := by
  have hh (i) : ∃ p : Formula X, p.operations ≤ 0 ∧ ∀ x, p.value x = f x i := by
    rcases h i with ⟨c,hc⟩|⟨j,hj⟩
    · exact ⟨.scalar c,le_rfl,fun x => (hc x).symm⟩
    · exact ⟨.read j,le_rfl,fun x => (hj x).symm⟩
  choose p hp hq using hh
  simpa using df_formula_bound p (f:=f) (fun x i => hq i x) hp

theorem invert_one (h : Fintype.card I ≤ 1) : Inverts I 1 := by
  haveI : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp h
  let U := pd I
  let load := fun x : Data (I × I) => Sum.elim (fun _ : Unit => (1 : ℝ)) x
  have hl : DF load 0 := hardwire _ (by
    rintro (a|i)
    · exact Or.inl ⟨_,fun _ => rfl⟩
    · exact Or.inr ⟨_,fun _ => rfl⟩)
  let V := {x : Data (Unit ⊕ (I × I)) | ∀ i : I × I, x (.inr i) ≠ 0}
  have hm : MapsTo load U V := by
    intro x hx i
    obtain ⟨a,b⟩ := i
    cases Subsingleton.elim a b
    exact (show (unpack x).PosDef from hx).diag_pos.ne'
  have hc := (Budget.of_df hl U).compOn
    (Budget.divide (U:=V) (fun _ : I × I => .inl ()) Sum.inr (fun _ h => h)) hm
  rw [zero_add,Fintype.card_prod] at hc
  apply (hc.mono (by nlinarith : Fintype.card I * Fintype.card I ≤ 1) le_rfl).congrOn
  rintro x hx ⟨a,b⟩
  cases Subsingleton.elim a b
  let A := unpack x
  have hp : A.PosDef := hx
  have he := congrArg (fun T : Matrix I I ℝ => T a a)
    (mul_nonsing_inv A ((isUnit_iff_isUnit_det _).mp hp.isUnit))
  simp only [Matrix.mul_apply,one_apply,ite_true] at he
  rw [Finset.sum_eq_single a] at he
  · change 1 / A a a = A⁻¹ a a
    exact (div_eq_iff hp.diag_pos.ne').mpr (by rw [mul_comm,he])
  · intro i _ hn; exact (hn (Subsingleton.elim _ _)).elim
  · simp

theorem Stage.HasMat.invert {A : Data X → Matrix I I ℝ} {R : Stage U s}
    (ha : R.HasMat A) (hp : ∀ x ∈ U, (A x).PosDef) (hb : Inverts I t) :
    ∃ T : Stage U (s+t), R.Carries T ∧ T.HasMat (fun x => (A x)⁻¹) := by
  obtain ⟨T,hh,ht⟩ := R.extend (fun x => pack (A x)) (fun i => ha _ _) hb hp
  exact ⟨T,hh,fun i j => ht (i,j)⟩

theorem Inverts.reindex (e : I ≃ J) (h : Inverts I s) : Inverts J s := by
  let f := fun x : Data (J × J) => pack ((unpack x).submatrix e e)
  have hg := (Budget.read (pd J) (fun i : I × I => (e i.1,e i.2))).compOn h
    (fun x hx => (show (unpack x).PosDef from hx).submatrix e.injective)
  rw [zero_add] at hg
  apply (hg.view (fun i : J × J => (e.symm i.1,e.symm i.2))).congr
  intro x i
  change ((Matrix.reindex e.symm e.symm (unpack x))⁻¹) (e.symm i.1) (e.symm i.2) = _
  rw [Matrix.inv_reindex]
  simp [pack]

end MatrixComplexity.RidgePrediction
