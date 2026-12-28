import MatrixComplexityLean.RidgeAlgorithms

/-! # Embedding ridge weights into one nonsingular system by wiring -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

open Matrix ArithmeticFormula

variable {n d s t : ℕ} {ext : Bool} {U : Set (Data X)} {V : Set (Data I)}
  {f : Data X → Data I} {g : Data I → Data J}

def system (x : Data (ResponseIn n d)) :=
  fromBlocks (1 : Sq n ℝ) (left x) (left x)ᵀ (-(1:Sq d ℝ))

theorem system_unit (x : Data (ResponseIn n d)) : IsUnit (system x).det := by
  have h : -(1:Sq d ℝ) - (left x)ᵀ * left x = -gram (left x) := by
    rw [gram]; abel
  rw [system,Matrix.det_fromBlocks_one₁₁,h,Matrix.det_neg]
  exact (IsUnit.neg (isUnit_one)).pow _ |>.mul (gram_unit _)

theorem system_sol (x : Data (ResponseIn n d)) :
    (system x)⁻¹ *ᵥ Sum.elim (rhs x) (0 : Data (Fin d)) =
    Sum.elim (rhs x - left x *ᵥ weights x) (weights x) := by
  have hw : gram (left x) *ᵥ weights x = (left x)ᵀ *ᵥ rhs x := by
    rw [weights,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (gram_unit _),Matrix.one_mulVec]
  rw [gram,Matrix.add_mulVec,Matrix.one_mulVec] at hw
  have h : system x *ᵥ Sum.elim (rhs x - left x *ᵥ weights x) (weights x) =
      Sum.elim (rhs x) (0 : Data (Fin d)) := by
    rw [system,Matrix.fromBlocks_mulVec]
    simp only [Function.comp_def,Sum.elim_inl,Sum.elim_inr,Matrix.one_mulVec,sub_add_cancel,
      Matrix.neg_mulVec,Matrix.mulVec_sub,Matrix.mulVec_mulVec]
    rw [← hw,add_sub_cancel_right,add_neg_cancel,Matrix.one_mul,sub_add_cancel]
  rw [← h,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (system_unit _),Matrix.one_mulVec]

def stackInput (x : Data (ResponseIn n d)) : Data (ResponseIn (n+d) (n+d)) :=
  let e : Fin n ⊕ Fin d ≃ Fin (n+d) := finSumFinEquiv
  Sum.elim (pack (Matrix.reindex e e (system x))) (Sum.elim (rhs x) 0 ∘ e.symm)

theorem stack_free (n d : ℕ) : DF (stackInput (n:=n) (d:=d)) 0 := by
  apply hardwire
  let e : Fin n ⊕ Fin d ≃ Fin (n+d) := finSumFinEquiv
  rintro (⟨i,j⟩|i)
  · obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective j
    simp only [stackInput,Sum.elim_inl,pack,Matrix.reindex_apply,Matrix.submatrix_apply,
      show (finSumFinEquiv : Fin n ⊕ Fin d ≃ Fin (n+d)) = e from rfl,Equiv.symm_apply_apply]
    rcases a with a|a <;> rcases b with b|b
    · exact Or.inl ⟨(1:Sq n ℝ) a b,fun _ => rfl⟩
    · exact Or.inr ⟨.inl (a,b),fun _ => rfl⟩
    · exact Or.inr ⟨.inl (b,a),fun _ => rfl⟩
    · exact Or.inl ⟨(-(1:Sq d ℝ)) a b,fun _ => rfl⟩
  · obtain ⟨a,rfl⟩ := e.surjective i
    simp only [stackInput,Sum.elim_inr,Function.comp_apply,
      show (finSumFinEquiv : Fin n ⊕ Fin d ≃ Fin (n+d)) = e from rfl,Equiv.symm_apply_apply]
    cases a with
    | inl a => exact Or.inr ⟨.inr a,fun _ => rfl⟩
    | inr a => exact Or.inl ⟨0,fun _ => rfl⟩

theorem weights_of_solve (h : Gates ext (solveDomain (n+d)) solve s) :
    Gates ext univ (weights (n:=n) (d:=d)) s := by
  let e : Fin n ⊕ Fin d ≃ Fin (n+d) := finSumFinEquiv
  have hm : MapsTo stackInput (univ : Set (Data (ResponseIn n d))) (solveDomain (n+d)) := by
    intro x _
    change IsUnit (Matrix.reindex e e (system x)).det
    rw [Matrix.det_reindex_self]
    exact system_unit _
  apply ((h.after (stack_free _ _) hm).view fun i => e (.inr i)).congr
  intro x i
  let y := Sum.elim (rhs x) (0 : Data (Fin d))
  change ((Matrix.reindex e e (system x))⁻¹ *ᵥ (y ∘ e.symm)) (e (.inr i)) = _
  rw [Matrix.inv_reindex,Matrix.reindex_apply,Matrix.submatrix_mulVec_equiv]
  simp [Function.comp_def,y,system_sol]

end MatrixComplexity.RidgePrediction
