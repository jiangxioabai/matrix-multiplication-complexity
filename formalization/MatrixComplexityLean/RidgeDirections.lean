import MatrixComplexityLean.RidgeFactors

/-! # Coefficient shears and Euler directions -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

variable {r k : ℕ} [Algebra ℝ K] [Algebra ℂ K] (s : Env r k X K) (o : Fin r)

def rot (b : Bool) (i j : Fin r) : Diff K := s.d (Sum.elim
  (fun w => if b = w.1 ∧ w.2.2 = i then s.t j / s.t i * factor s o b w.2.1 j else 0)
  (fun _ => 0))

def liftCol (b : Bool) (i : Fin r) (j : Fin k) : Diff K := s.d (Sum.elim
  (fun _ => 0)
  (Sum.elim (fun w => if b = w.1 ∧ w.2.2 = j then col s o b i w.2.1 else 0) (fun _ => 0)))

def motion (i j : Fin r) : Diff K :=
  if i = j then s.e i else if i < j then rot s o true i j else rot s o false j i

theorem rot_small (b : Bool) {i j : Fin r} (h : i < j) :
    s.M.Small (rot s o b i j) := by
  apply s.coeff
  rintro (⟨b',a,c⟩|x)
  · simp only [Sum.elim_inl]
    split
    · have hb : s.M.At (factor s o b a j) (shear o a j) := factor_base s o b a j
      simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using (s.ratio i j h).mul hb
    · simpa using s.M.zero
  · simpa using s.M.zero

theorem lift_small (b : Bool) (i : Fin r) (j : Fin k) :
    s.M.Small (liftCol s o b i j) := by
  apply s.coeff
  rintro (a|⟨b',a,c⟩|x)
  · simpa using s.M.zero
  · simp only [Sum.elim_inr,Sum.elim_inl]
    split
    · have hb : s.M.At (factor s o b a i) (shear o a i) := factor_base s o b a i
      simpa [col,div_eq_mul_inv,mul_assoc] using hb.mul (s.tiny i)
    · simpa using s.M.zero
  · simpa using s.M.zero

theorem motion_log (i j : Fin r) {x : K} (hx : x ≠ 0) :
    s.M.At (motion s o i j x / x) (if i = j then (s.V.wt j x:K) else 0) := by
  unfold motion
  by_cases h : i = j
  · subst j; simp only [ite_true]; exact s.euler i x hx
  rw [if_neg h,if_neg h]
  split
  · exact rot_small s o true ‹i < j› x
  · exact rot_small s o false (lt_of_le_of_ne (le_of_not_gt ‹¬i < j›) (Ne.symm h)) x

theorem diff_shear (d : Diff K) (a i : Fin r) : d (shear o a i) = 0 := by
  simp only [shear,Matrix.sub_apply,Matrix.one_apply,hollow,Matrix.of_apply,map_sub]
  split_ifs <;> simp

theorem rot_col (b : Bool) (i j : Fin r) (c : Bool) (l a : Fin r) :
    rot s o b i j (col s o c l a) = if b = c ∧ l = i then col s o c j a else 0 := by
  simp only [col,rot,Derivation.leibniz,s.dt,smul_zero,zero_add,smul_eq_mul,factor,
    Matrix.of_apply,map_add,diff_shear,s.dz,Sum.elim_inl]
  split
  · next h => obtain ⟨rfl,rfl⟩ := h; field_simp [s.tn]; ring
  · simp

theorem rot_block (b : Bool) (i j : Fin r) (c : Bool) (a : Fin r) (l : Fin k) :
    rot s o b i j (block s c a l) = 0 := by
  simp [rot,block,s.dz]

theorem lift_col (b : Bool) (i : Fin r) (j : Fin k) (c : Bool) (l a : Fin r) :
    liftCol s o b i j (col s o c l a) = 0 := by
  simp only [col,liftCol,Derivation.leibniz,s.dt,smul_zero,zero_add,smul_eq_mul,factor,
    Matrix.of_apply,map_add,diff_shear,s.dz,Sum.elim_inl,mul_zero]

theorem lift_block (b : Bool) (i : Fin r) (j : Fin k) (c : Bool) (a : Fin r) (l : Fin k) :
    liftCol s o b i j (block s c a l) = if b = c ∧ l = j then col s o c i a else 0 := by
  simp only [liftCol,block,Matrix.of_apply,s.dz,Sum.elim_inr,Sum.elim_inl]
  split
  · next h => rw [h.1]
  · rfl

attribute [-instance] Module.complexToReal in
theorem e_col (i : Fin r) (c : Bool) (l a : Fin r) :
    s.e i (col s o c l a) = if i = l then col s o c l a / 2 else 0 := by
  rw [col,(s.e i).leibniz,s.ec _ _ (factor_core _ _ _ _ _),s.et,smul_zero,add_zero,smul_eq_mul]
  split <;> simp [col,mul_div_assoc]

theorem rot_W (b : Bool) (i j a c : Fin r) :
    rot s o b i j (W s o a c) =
      if b then col s o false i a * col s o true j c else col s o false j a * col s o true i c := by
  rw [W,Matrix.of_apply,map_sum,Finset.sum_eq_single i]
  · cases b <;> simp [Derivation.leibniz,rot_col,smul_eq_mul,mul_comm]
  · intro l _ hn; simp [Derivation.leibniz,rot_col,hn]
  · simp

theorem lift_W (b : Bool) (i : Fin r) (j : Fin k) (a c : Fin r) :
    liftCol s o b i j (W s o a c) = 0 := by
  simp [W,map_sum,Derivation.leibniz,lift_col]

theorem motion_W (i j a c : Fin r) : motion s o i j (W s o a c) =
    col s o false i a * col s o true j c := by
  rw [motion]
  split
  · next h =>
      subst j
      rw [W,Matrix.of_apply,map_sum,Finset.sum_eq_single i]
      · simp [Derivation.leibniz,e_col,smul_eq_mul]; ring
      · intro l _ hn; simp [Derivation.leibniz,e_col,Ne.symm hn]
      · simp
  · split <;> simp [rot_W]

theorem motion_block (i j : Fin r) (b : Bool) (a : Fin r) (l : Fin k) :
    motion s o i j (block s b a l) = 0 := by
  rw [motion]
  split
  · exact s.ec _ _ (s.cz _)
  · split <;> rw [rot_block]

end MatrixComplexity.RidgePrediction
