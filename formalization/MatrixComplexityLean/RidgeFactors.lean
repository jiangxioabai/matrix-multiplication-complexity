import MatrixComplexityLean.RidgeBridge

/-! # Generic changes of basis with a fully supported inverse column -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]


abbrev Params (r k : ℕ) (X : Type) :=
  (Bool × Fin r × Fin r) ⊕ (Bool × Fin r × Fin k) ⊕ X

abbrev Env (r k : ℕ) (X K : Type) [Field K] [Algebra ℝ K] [Algebra ℂ K] :=
  Series r (Params r k X) K

variable {r k : ℕ} [Algebra ℝ K] [Algebra ℂ K] (s : Env r k X K) (o : Fin r)

def hollow (o : Fin r) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j => if i ≠ o ∧ j = o then 1 else 0

def shear (o : Fin r) : Matrix (Fin r) (Fin r) K := 1 - hollow o

theorem hollow_sq : (hollow o * hollow o : Matrix (Fin r) (Fin r) K) = 0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : k = o <;> simp [hollow,h]

theorem shear_mul : shear o * (1 + hollow o : Matrix (Fin r) (Fin r) K) = 1 := by
  simp [shear,sub_mul,mul_add,hollow_sq]

theorem shear_unit : IsUnit (shear (K:=K) o).det :=
  Matrix.isUnit_det_of_right_inverse (shear_mul o)

theorem shear_inv (i : Fin r) : (shear o : Matrix (Fin r) (Fin r) K)⁻¹ i o = 1 := by
  rw [Matrix.inv_eq_right_inv (shear_mul o)]
  by_cases h : i = o <;> simp [Matrix.one_apply,hollow,h]

def factor (b : Bool) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j => shear o i j + s.z (.inl (b,i,j))

theorem factor_core (b : Bool) (i j : Fin r) : factor s o b i j ∈ s.core := by
  unfold factor
  rw [Matrix.of_apply]
  apply s.core.add_mem _ (s.cz _)
  simp only [shear,Matrix.sub_apply,Matrix.one_apply,hollow,Matrix.of_apply]
  apply s.core.sub_mem <;> split <;> simp

theorem factor_base (b : Bool) :
    s.M.bridge.Mat (fun _ => factor s o b) (shear o) := by
  intro i j
  have h : s.M.At (shear o i j) (shear o i j) := by
    simp only [shear,Matrix.sub_apply,Matrix.one_apply,hollow,Matrix.of_apply]
    apply s.M.minus <;> split <;> first | exact s.M.one | exact s.M.zero
  change s.M.At (shear o i j + s.z (.inl (b,i,j))) (shear o i j)
  simpa using h.add (s.nz (.inl (b,i,j)))

theorem factor_unit (b : Bool) : IsUnit (factor s o b).det := by
  have h : s.M.At (factor s o b).det (shear o).det := (factor_base s o b).det
  exact isUnit_iff_ne_zero.mpr (h.ne (shear_unit o).ne_zero)

theorem factor_nonzero (b : Bool) (i : Fin r) : (factor s o b)⁻¹ i o ≠ 0 := by
  have h : s.M.At ((factor s o b)⁻¹ i o) ((shear o)⁻¹ i o) :=
    ((factor_base s o b).inv (shear_unit o)) i o
  exact h.ne (by rw [shear_inv]; exact one_ne_zero)

theorem inv_core (b : Bool) (i j : Fin r) : (factor s o b)⁻¹ i j ∈ s.core := by
  have h : (subBridge s.core).Mat (fun _ => factor s o b) (factor s o b) :=
    factor_core s o b
  exact h.inv trivial i j

def col (b : Bool) (i a : Fin r) : K := factor s o b a i * s.t i

def block (b : Bool) : Matrix (Fin r) (Fin k) K :=
  Matrix.of fun a i => s.z (.inr (.inl (b,a,i)))

def noise (i : X) : K := s.z (.inr (.inr i))

def W : Matrix (Fin r) (Fin r) K := Matrix.of fun a b =>
  ∑ i, col s o false i a * col s o true i b

theorem W_factor :
    W s o = factor s o false * Matrix.diagonal (fun i => s.t i * s.t i) * (factor s o true)ᵀ := by
  ext a b
  rw [W,Matrix.of_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal,Matrix.transpose_apply,col,col]
  ring

theorem W_unit : IsUnit (W s o).det := by
  rw [W_factor,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_transpose]
  exact ((factor_unit s o _).mul (isUnit_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (s.tn i) (s.tn i)))).mul (factor_unit s o _)

def residueCoeff (i : Fin r) : K := (factor s o true)⁻¹ i o * (factor s o false)⁻¹ i o

theorem W_read :
    (W s o)⁻¹ o o = ∑ i, residueCoeff s o i * (s.t i * s.t i)⁻¹ := by
  let v := fun i => s.t i*s.t i
  have hm : Matrix.diagonal v * Matrix.diagonal (fun i => (v i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [v,s.tn,← mul_inv_rev,Matrix.diagonal_one]
  have hi : (W s o)⁻¹ = ((factor s o true)⁻¹)ᵀ *
      Matrix.diagonal (fun i => (v i)⁻¹) * (factor s o false)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [W_factor,Matrix.transpose_nonsing_inv]
    have ht : IsUnit (factor s o true)ᵀ.det := by rw [Matrix.det_transpose]; exact factor_unit _ _ _
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (factor s o true)ᵀ,
      ← Matrix.mul_assoc (factor s o true)ᵀ,Matrix.mul_nonsing_inv _ ht,Matrix.one_mul]
    change factor s o false * (Matrix.diagonal v * _) = 1
    rw [← Matrix.mul_assoc (Matrix.diagonal v),hm,Matrix.one_mul,
      Matrix.mul_nonsing_inv _ (factor_unit _ _ _)]
  rw [hi,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  unfold v residueCoeff
  ring

theorem W_poles (p : Fin r) : (W s o)⁻¹ o o ∉ s.V.reg p := by
  rw [W_read]
  let f := fun i => residueCoeff s o i * (s.t i * s.t i)⁻¹
  have hc (i) : residueCoeff s o i ∈ s.core := s.core.mul_mem (inv_core _ _ _ _ _) (inv_core _ _ _ _ _)
  have hn (i) : residueCoeff s o i ≠ 0 := mul_ne_zero (factor_nonzero s o true i) (factor_nonzero s o false i)
  have htail : (∑ i ∈ Finset.univ.erase p, f i) ∈ s.V.reg p := by
    refine (s.V.reg p).sum_mem (fun i hi => ?_)
    apply (s.V.reg p).mul_mem (s.good p (hc i))
    rw [mul_inv_rev]
    exact (s.V.reg p).mul_mem (s.t_other i p (Finset.mem_erase.mp hi).1)
      (s.t_other i p (Finset.mem_erase.mp hi).1)
  intro h
  have hh : f p ∈ s.V.reg p := by
    have hh := (s.V.reg p).sub_mem h htail
    change ∑ i, f i - ∑ i ∈ Finset.univ.erase p, f i ∈ s.V.reg p at hh
    rwa [← Finset.sum_erase_add _ f (Finset.mem_univ p),add_sub_cancel_left] at hh
  apply s.t_bad p
  simpa [f,← mul_assoc,hn p] using (s.V.reg p).mul_mem (s.good p (s.core.inv_mem (hc p))) hh

theorem W_at : s.N.bridge.Mat (fun _ => W s o) (W s o) := by
  intro i j
  have h (b : Bool) (l a : Fin r) : s.N.At (col s o b l a) (col s o b l a) :=
    (s.nc _ (factor_core s o b a l)).mul (s.nt l)
  change s.N.At (W s o i j) (W s o i j)
  simp only [W,Matrix.of_apply]
  exact Place.total _ fun l _ => (h false l i).mul (h true l j)

theorem W_good (i j p : Fin r) : W s o i j ∈ s.V.reg p := by
  have h (b : Bool) (l a : Fin r) : col s o b l a ∈ s.V.reg p :=
    (s.V.reg p).mul_mem (s.good p (factor_core s o b a l)) (s.t_good l p)
  rw [W,Matrix.of_apply]
  exact (s.V.reg p).sum_mem fun l _ => (s.V.reg p).mul_mem (h false l i) (h true l j)

end MatrixComplexity.RidgePrediction
