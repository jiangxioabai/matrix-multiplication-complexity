import MatrixComplexityLean.PolynomialAttentionInputs

/-!
# Removing normalization by two local evaluations

Instead of applying forward differentiation explicitly, evaluate the
given circuit at the original input and after one fixed small shift of
a value coordinate. On the common open neighborhood this difference
is exactly the shift times the required derivative, because the target
is linear in that coordinate. The construction remains valid even on
domains too small to allow a shift by one.
-/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention

open CircuitWork ArithmeticFormula Set Filter
open scoped Topology

variable {N d r s : ℕ}

def taylorCost (r : ℕ) := r+1 + ∑ k ∈ Finset.range (r+1), (k+1)

theorem df_taylor (I : Type*) [Fintype I] (r : ℕ) :
    DF (fun (z : Data I) i => expTaylor r (z i)) (Fintype.card I * taylorCost r) := by
  apply df_formula_bound (fun i => Formula.sumRange
    (fun k => .binary .mul ((Formula.read i).pow k) (.scalar (k.factorial : ℝ)⁻¹)) (r+1))
  · simp [Formula.value, Operation.value, expTaylor, div_eq_mul_inv]
  · simp [Formula.sumRange_operations, Formula.operations, Formula.pow_operations, taylorCost]

theorem df_anchor (a : Fin N) (r d : ℕ) :
    DF (fun (z : Data (Inputs N d)) i => expTaylor r (score z i a)) (N*(d*2)+N*taylorCost r) := by
  have h := (df_dot (qPort (d := d) (N := N)) (fun _ => kPort a)).thenDo (df_taylor _ r)
  simpa only [Fintype.card_fin] using! h

def move (a : Fin N) (h : ℝ) (z : Data (Inputs N d)) : Data (Inputs N d) :=
  fun i => z i + if i = vPort a then h else 0

theorem df_move (a : Fin N) (h : ℝ) (d : ℕ) :
    DF (move (d := d) a h) (2*(N*d)+N) := by
  have hw : Fintype.card (Inputs N d) * 1 = 2*(N*d)+N := by simp [Inputs, Rows, two_mul]
  rw [← hw]
  exact df_formula_bound (fun i => .binary .add (.read i) (.scalar (if i = vPort a then h else 0)))
    (fun _ _ => rfl) (fun _ => le_rfl)

theorem move_neighborhood (a : Fin N) {U : Set (Data (Inputs N d))}
    (ho : IsOpen U) {b : Data (Inputs N d)} (hb : b ∈ U) :
    ∃ h : ℝ, h ≠ 0 ∧ U ∩ move a h ⁻¹' U ∈ 𝓝 b := by
  have hh : Continuous (fun h => move a h b) := by
    apply continuous_pi
    intro i
    simp only [move]
    split <;> fun_prop
  have h0 : move a 0 b = b := by funext; simp [move]
  have ht : Tendsto (fun h => move a h b) (𝓝[≠] (0 : ℝ)) (𝓝 b) := by
    simpa only [h0] using (hh.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  obtain ⟨h,hne,hin⟩ := (eventually_mem_nhdsWithin.and (ht.eventually (ho.eventually_mem hb))).exists
  have hc : Continuous (move (d := d) a h) := by unfold move; fun_prop
  exact ⟨h,hne,inter_mem (ho.mem_nhds hb) ((ho.preimage hc).mem_nhds hin)⟩

theorem difference [NeZero N] (hr : Even r) (a i : Fin N) (h : ℝ) (z : Data (Inputs N d)) :
    attention N d r (move a h z) i - attention N d r z i =
       expTaylor r (score z i a) * h / denominator N d r z i := by
  have hscore (j : Fin N) : score (move a h z) i j = score z i j := by
    simp [score, move, qPort, kPort, vPort]
  have hd : denominator N d r (move a h z) i = denominator N d r z i := by simp [denominator, hscore]
  have hv (j : Fin N) : move a h z (vPort j) = z (vPort j) + if j = a then h else 0 :=
    by simp [move, vPort]
  rw [attention, attention, hd, ← sub_div]
  simp [numerator, readout, hscore, hv, mul_add, Finset.sum_add_distrib, mul_ite]

private abbrev Three (N : ℕ) := (Fin N ⊕ Fin N) ⊕ Fin N

private def recoverPair (h : ℝ) (x : Data (Three N)) : Data (Fin N ⊕ Fin N) :=
  Sum.elim (fun i => x (.inl (.inl i)) * x (.inr i) * h)
    (fun i => x (.inl (.inr i)) - x (.inl (.inl i)))

private theorem df_recoverPair (h : ℝ) (N : ℕ) : DF (recoverPair (N := N) h) ((N+N)*2) := by
  rw [show N+N = Fintype.card (Fin N ⊕ Fin N) by simp]
  apply df_formula_bound (Sum.elim
    (fun i => Formula.binary .mul (.binary .mul (.read (.inl (.inl i))) (.read (.inr i))) (.scalar h))
    (fun i => Formula.binary .sub (.read (.inl (.inr i))) (.read (.inl (.inl i)))))
  · intro z j; cases j <;> rfl
  · intro j; cases j <;> simp [Formula.operations]

def recoveryCost (N d r s : ℕ) := s + (2*(N*d)+N + s) + (N*(d*2)+N*taylorCost r) + (N+N)*2 + N

theorem recover_local_numerator [NeZero N] {U : Set (Data (Inputs N d))}
    (hr : Even r) (ho : IsOpen U) {b : Data (Inputs N d)} (hb : b ∈ U)
    (hc : EAC U (attention N d r) s) :
    ∃ V ∈ 𝓝 b, EAC V (numerator N d r) (recoveryCost N d r s) := by
  let a : Fin N := 0
  obtain ⟨h,hh,hU⟩ := move_neighborhood a ho hb
  let V := U ∩ move (d := d) a h ⁻¹' U
  refine ⟨V,hU,?_⟩
  have hfirst := hc.restrict (inter_subset_left (s := U) (t := move a h ⁻¹' U))
  have hsecond := ((df_move a h d).asEAC V).compOn hc (fun _ hx => hx.2)
  have hboth := ((hfirst.pair hsecond).pair ((df_anchor a r d).asEAC V)).thenDo
    ((df_recoverPair h N).asEAC univ)
  have hne (z : Data (Inputs N d)) (i : Fin N) :
      attention N d r (move a h z) i - attention N d r z i ≠ 0 := by
    rw [difference hr]
    exact div_ne_zero (mul_ne_zero (expTaylor_pos hr _).ne' hh) (denominator_pos hr _ _).ne'
  apply (hboth.quotients (Sum.inl : Fin N → Fin N ⊕ Fin N) Sum.inr (fun z _ i => hne z i)).mono
    (by simp [recoveryCost]) |>.congr
  intro z i
  change (attention N d r z i * expTaylor r (score z i a) * h) /
    (attention N d r (move a h z) i - attention N d r z i) = numerator N d r z i
  rw [div_eq_iff (hne _ _), difference hr, attention]
  ring

end MatrixComplexity.ExactPolynomialAttention
