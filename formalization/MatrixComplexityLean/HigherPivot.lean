import MatrixComplexityLean.HigherGrouping

/-! # A rank chart through a maximal image with no minor selection -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


namespace Flatten

open Matrix LinearMap
variable {u v c : ℕ}

abbrev Block (u v : ℕ) := Matrix (Fin u) (Fin v) ℝ

theorem pivot (A : Block u v) (h : A.rank = c) :
    ∃ (P : Block c u) (Q : Block v c), P*(A*Q) = 1 := by
  let f := A.toLin'
  let R := LinearMap.range f
  have hr : Module.finrank ℝ R = c := h
  let E := LinearEquiv.ofFinrankEq (R:=ℝ) R (Fin c → ℝ)
    (by simpa [Module.finrank_pi] using hr)
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr f.surjective_rangeRestrict)
  obtain ⟨k,hk⟩ := R.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr R.subtype_injective)
  let P := E.toLinearMap.comp k
  let Q := g.comp E.symm.toLinearMap
  refine ⟨LinearMap.toMatrix' P,LinearMap.toMatrix' Q,?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix',
    Matrix.toLin'_one]
  apply LinearMap.ext
  intro x
  have hg' : f (g (E.symm x)) = R.subtype (E.symm x) :=
    congrArg Subtype.val (DFunLike.congr_fun hg (E.symm x))
  have hk' : k (R.subtype (E.symm x)) = E.symm x := DFunLike.congr_fun hk (E.symm x)
  change E (k (f (g (E.symm x)))) = x
  rw [hg',hk',E.apply_symm_apply]

theorem factor (A : Block u v) (P : Block c u) (Q : Block v c)
    (h : A.rank ≤ c) (hw : IsUnit (P*(A*Q)).det) :
    A = (A*Q)*((P*(A*Q))⁻¹ * (P*A)) := by
  let U := A*Q
  let B := (P*U)⁻¹*P
  have hb : B*U = 1 := by unfold B; rw [Matrix.mul_assoc,nonsing_inv_mul _ hw]
  have hu : c ≤ U.rank := by
    have hh := rank_mul_le_right B U
    rwa [hb,Matrix.rank_one,Fintype.card_fin] at hh
  have hs : LinearMap.range U.toLin' ≤ LinearMap.range A.toLin' := by
    unfold U
    rw [Matrix.toLin'_mul]
    exact LinearMap.range_comp_le_range _ _
  have he := Submodule.eq_of_le_of_finrank_le hs (h.trans hu)
  have hba : U*(B*A) = A := by
    apply Matrix.toLin'.injective
    simp only [Matrix.toLin'_mul]
    apply LinearMap.ext
    intro x
    have hx : A.toLin' x ∈ LinearMap.range U.toLin' := he.symm ▸ LinearMap.mem_range_self _ _
    obtain ⟨y,hy⟩ := hx
    simp only [LinearMap.comp_apply,← hy]
    have he' := DFunLike.congr_fun (congrArg Matrix.toLin' hb) y
    rw [Matrix.toLin'_mul,Matrix.toLin'_one] at he'
    exact congrArg U.toLin' he'
  rw [← Matrix.mul_assoc (P*(A*Q))⁻¹]
  exact hba.symm

theorem rank_add (A B : Block u v) : (A+B).rank ≤ A.rank+B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  apply le_trans _ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,LinearMap.mem_range_self A.mulVecLin x,
    _,LinearMap.mem_range_self B.mulVecLin x,rfl⟩

theorem rank_sum (S : Finset I) (A : I → Block u v) (h : ∀ i, (A i).rank ≤ c) :
    (∑ i ∈ S, A i).rank ≤ S.card*c := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,add_mul,one_mul,add_comm (S.card*c)]
    exact (rank_add _ _).trans (Nat.add_le_add (h i) ih)

end Flatten

end MatrixComplexity.TensorAttention
