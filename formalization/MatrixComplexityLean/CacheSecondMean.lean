import MatrixComplexityLean.CacheScalarInstance

/-!
# Relative second-layer weights at a scalar edit

A negative query projection in the second layer makes the contribution
of the first token dominant at the origin. Every other value exceeds
the normalized mean there. This sign choice simplifies the trace test.
-/
noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates
open CircuitWork Set Tame Functional

variable {n d : ℕ} {a : Vec (Fin n)}

abbrev Line := Vec (Fin 1)
def reference (x : Line) := 2 * x 0

def deltaScore (a : Vec (Fin n)) (i j : Fin n) (x : Line) :=
  firstState a i x * (reference x - firstState a j x)

def relative (a : Vec (Fin n)) (i j : Fin n) (x : Line) :=
  if j ≤ i then Real.exp (deltaScore a i j x) else 0

def secondMean (a : Vec (Fin n)) (i : Fin n) (x : Line) :=
  (reference x + ∑ j, relative a i j x * firstState a j x) / (1 + ∑ j, relative a i j x)

theorem rel_positive (a : Vec (Fin n)) (i : Fin n) (x : Line) :
    0 < 1 + ∑ j, relative a i j x := by
  apply add_pos_of_pos_of_nonneg one_pos
  exact Finset.sum_nonneg fun j _ => by unfold relative; split <;> positivity

theorem second_state_port {L : ℕ} (hL : 3 ≤ L) (f : Fin d) (a : Vec (Fin n))
    (x : Line) (i : Fin n) :
    statePort (L:=L) f a x (⟨2,hL⟩,.inr i) = firstState a i x + secondMean a i x := by
  let H := (scalarLayer f 0).hidden splitTime (table f a x)
  let S := (scalarLayer f 1).scores H
  let M := maskedWeight splitTime S (.inr i)
  let C := Real.exp (-(firstState a i x * reference x))
  have hs (j) : S (.inr i) j = -(H (.inr i) f * H j f) := by
    simp only [S,CacheLayer.scores,scalarLayer,Matrix.mul_neg,Matrix.neg_mul,Matrix.neg_apply,
      routed_scores]
  have h₁ : H (.inl 0) f = reference x := scalar_first_token f a x
  have h₂ (j) : H (.inr j) f = firstState a j x := scalar_first f a x j
  have he : M (.inl 0) = C := by
    simp [M,maskedWeight,splitTime,hs,h₁,h₂,C]
  have hu (j) : M (.inr j) = C * relative a i j x := by
    simp only [M,maskedWeight,splitTime,Sum.elim_inr,add_le_add_iff_left,hs,h₂,
      relative,Fin.le_def,C]
    split
    · rw [← Real.exp_add]
      unfold deltaScore
      congr 1
      ring
    · rw [mul_zero]
  change (scalarLayer f 1).hidden splitTime H (.inr i) f = _
  rw [scalar_step]
  change H (.inr i) f + (∑ j, M j * H j f) / ∑ j, M j = _
  simp only [Fintype.sum_sum_type,Fintype.sum_unique,Fin.default_eq_zero,he,hu,h₁,h₂,mul_assoc,
    ← Finset.mul_sum]
  congr 1
  have hh : C ≠ 0 := (Real.exp_pos _).ne'
  unfold secondMean
  rw [← mul_add,show C + C * (∑ j, relative a i j x) =
      C * (1 + ∑ j, relative a i j x) by ring]
  exact mul_div_mul_left _ _ hh

theorem first_large (ha : ∀ j, n+1 < a j) (i : Fin n) :
    n+1 < firstState a i (0 : Line) := by
  have hp (j) : 0 < a j := by linarith [ha j, Nat.cast_nonneg (α:=ℝ) n]
  exact (ha i).trans (lt_add_of_pos_right _ (mean_zero_pos hp i))

theorem second_sign (ha : ∀ j, n+1 < a j) (i j : Fin n) :
    secondMean a i 0 < firstState a j (0 : Line) := by
  let H := fun j => firstState a j (0 : Line)
  have hH (j) : (n:ℝ)+1 < H j := first_large ha j
  have hp (j) : 0 < H j := by linarith [hH j,Nat.cast_nonneg (α:=ℝ) n]
  have he (j) : relative a i j 0 * H j ≤ 1/((n:ℝ)+1) := by
    unfold relative
    split
    · have he' : deltaScore a i j 0 = -(H i * H j) := by simp [deltaScore,reference,H]
      rw [he',Real.exp_neg,inv_mul_eq_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      nlinarith [Real.add_one_le_exp (H i * H j),mul_lt_mul_of_pos_right (hH i) (hp j)]
    · simp; positivity
  have hu : ∑ j, relative a i j 0 * H j < 1 :=
    lt_of_le_of_lt (Finset.sum_le_sum fun j _ => he j) (by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div]
      exact (div_lt_one (by positivity)).mpr (by linarith))
  apply lt_trans _ (show (1:ℝ) < H j by linarith [hH j,Nat.cast_nonneg (α:=ℝ) n])
  apply (div_lt_one (rel_positive _ _ _)).mpr
  have hn : 0 ≤ ∑ j, relative a i j 0 :=
    Finset.sum_nonneg fun _ _ => by unfold relative; split <;> positivity
  have hr : reference 0 = 0 := by simp [reference]
  rw [hr,zero_add]
  exact hu.trans_le (le_add_of_nonneg_right hn)

end MatrixComplexity.TransformerCacheUpdates
