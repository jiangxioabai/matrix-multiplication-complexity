import MatrixComplexityLean.PolynomialAttentionSelectors

/-!
# Taking the test gradient and the two input coefficients

The derivative in the test coordinate is taken first. The two input
directions are applied to the compiled gradient, in the same order as
in the mixed-derivative rank bound.
-/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention.Selectors

open CircuitWork BilinearAlgorithms DeltaRule
open MatrixProductVerification.AnalyticRank

variable {N d r h m n D k s : ℕ}

def left (v : Variables h m n) (x : BatchLeft h m n) : ℝ := if v = .inl x then 1 else 0
def right (v : Variables h m n) (y : BatchRight h n m) : ℝ := if v = .inr (.inl y) then 1 else 0
def test (z : BatchOutput h m m) : Variables h m n := .inr (.inr z)

def a (x : BatchLeft h m n) (p : Cell h m n) : ℝ :=
  if (p.2.1,p.1.2,p.2.2) = x then 1 else 0

def b (y : BatchRight h n m) (z : BatchOutput h m m) (p : Cell h m n) : ℝ :=
  if p.1 = (z.1,z.2.1) then (if (p.2.1,p.2.2,z.2.2) = y then 1 else 0) else 0

def slice (x : BatchLeft h m n) (y : BatchRight h n m) (z : BatchOutput h m m) (u w t : ℝ) :=
  axis (plane left right x y u w) (test z) t

theorem slice_left (x : BatchLeft h m n) (y : BatchRight h n m) (z : BatchOutput h m m)
    (u w t : ℝ) (i : BatchLeft h m n) :
    slice x y z u w t (.inl i) = u * (if i=x then 1 else 0) := by
  simp [slice, axis, plane, left, right, test, Pi.single_apply]

theorem slice_right (x : BatchLeft h m n) (y : BatchRight h n m) (z : BatchOutput h m m)
    (u w t : ℝ) (i : BatchRight h n m) :
    slice x y z u w t (.inr (.inl i)) = w * (if i=y then 1 else 0) := by
  simp [slice, axis, plane, left, right, test, Pi.single_apply]

theorem slice_test (x : BatchLeft h m n) (y : BatchRight h n m) (z : BatchOutput h m m)
    (u w t : ℝ) (i : BatchOutput h m m) :
    slice x y z u w t (.inr (.inr i)) = t * (if i=z then 1 else 0) := by
  simp [slice, axis, plane, left, right, test, Pi.single_apply]

theorem slice_dot (x : BatchLeft h m n) (y : BatchRight h n m) (z : BatchOutput h m m)
    (u w t : ℝ) (p : Cell h m n) :
    (∑ j : Fin m, slice x y z u w t (.inr (.inr (p.1.1,p.1.2,j))) *
      slice x y z u w t (.inr (.inl (p.2.1,p.2.2,j)))) = t * (w * b y z p) := by
  rw [Fintype.sum_eq_single z.2.2]
  · simp only [slice_test, slice_right, b, Prod.mk.injEq, Prod.ext_iff, and_true]
    split_ifs <;> first | ring | grind
  · intro j hj
    rw [slice_test]
    simp [Prod.ext_iff, hj]

theorem centered_zero (labels : Fin h → Finset (Fin D)) (f : Polynomial ℝ)
    (x : BatchLeft h m n) (y : BatchRight h n m) (u w : ℝ) :
    centered labels f (plane left right x y u w) = 0 := by
  have he : reset (plane left right x y u w) = plane left right x y u w := by
    funext i
    rcases i with i|i|i <;> simp [reset, plane, left, right]
  rw [centered, he, sub_self]

theorem centered_slice (labels : Fin h → Finset (Fin D)) (f : Polynomial ℝ)
    (x : BatchLeft h m n) (y : BatchRight h n m) (z : BatchOutput h m m) (u w t : ℝ) :
    centered labels f (slice x y z u w t) =
      (∑ p, f.eval (offset labels p + u*a x p + t*(w*b y z p))) -
        ∑ p, f.eval (offset labels p + u*a x p) := by
  have hh (p : Cell h m n) : atCell labels (slice x y z u w t) p =
      offset labels p + u*a x p + t*(w*b y z p) := by
    rw [atCell, slice_dot, slice_left]; rfl
  have hh' (p : Cell h m n) : atCell labels (reset (slice x y z u w t)) p =
      offset labels p + u*a x p := by
    simp [atCell, reset, a, slice_left]
  simp only [centered, full, hh, hh']

def partialY (labels : Fin h → Finset (Fin D)) (f : Polynomial ℝ)
    (x : BatchLeft h m n) (y : BatchRight h n m) (z : BatchOutput h m m) (u w : ℝ) : ℝ :=
  ∑ p, f.derivative.eval (offset labels p + u*a x p) * (w*b y z p)

private theorem eval_affine (p : Polynomial ℝ) (c v : ℝ) :
    HasDerivAt (fun t : ℝ => p.eval (c + t*v)) (p.derivative.eval c * v) 0 := by
  have ht : HasDerivAt (fun t : ℝ => c+t*v) v 0 :=
    by simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v).const_add c)
  have h := (p.hasDerivAt (c+0*v)).comp (0 : ℝ) ht
  simpa only [Function.comp_def, zero_mul, add_zero] using h

theorem derivative_y (labels : Fin h → Finset (Fin D)) (f : Polynomial ℝ)
    (x : BatchLeft h m n) (y : BatchRight h n m) (z : BatchOutput h m m) (u w : ℝ) :
    HasDerivAt (fun t => centered labels f (slice x y z u w t))
      (partialY labels f x y z u w) 0 := by
  simp only [centered_slice]
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun p _ =>
    eval_affine f (offset labels p + u*a x p) (w*b y z p))).sub_const _

theorem partialY_mixed (labels : Fin h → Finset (Fin D)) (f : Polynomial ℝ)
    (x : BatchLeft h m n) (y : BatchRight h n m) (z : BatchOutput h m m) :
    deriv (leftSlope (partialY labels f x y z)) 0 =
      ∑ p, f.derivative.derivative.eval (offset labels p) * a x p * b y z p := by
  have hs (w : ℝ) : leftSlope (partialY labels f x y z) w =
      ∑ p, f.derivative.derivative.eval (offset labels p) * a x p * (w*b y z p) := by
    exact (HasDerivAt.fun_sum (fun p _ =>
      (eval_affine f.derivative (offset labels p) (a x p)).mul_const (w*b y z p))).deriv
  rw [funext hs]
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro p _
  exact (show HasDerivAt (fun w : ℝ => w * b y z p) (b y z p) 0 by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (b y z p)).const_mul _

theorem partialY_coefficients (labels : Fin h ↪ Finset (Fin D))
    (hl : ∀ g, (labels g).card = k)
    (x : BatchLeft h m n) (y : BatchRight h n m) (z : BatchOutput h m m) :
    deriv (leftSlope (partialY labels (twiceAntiderivative (labelSelector k)) x y z)) 0 =
      batchProductCoefficients h m n m (x,y,z) := by
  rw [partialY_mixed, derivative_derivative_twiceAntiderivative]
  rw [Fintype.sum_eq_single ((z.1,z.2.1),(x.1,x.2.2))]
  · simp only [offset, labelSelector_eval_inter _ _ (hl _) (hl _), EmbeddingLike.apply_eq_iff_eq,
      a, b, batchProductCoefficients, independentCopies, rectangularCoefficients, Prod.ext_iff,
      and_true, true_and, if_true]
    split_ifs <;> first | rfl | (simp <;> grind)
  · intro p hp
    unfold a b
    split_ifs <;> simp_all only [mul_zero, zero_mul, mul_one] <;> grind

theorem rank_bound (labels : Fin h ↪ Finset (Fin D)) (hl : ∀ g, (labels g).card = k)
    (hi : h*m ≤ N) (hj : h*n ≤ N) (hw : D+2*m ≤ d)
    (hp : DF (readout N d (fun x => (twiceAntiderivative (labelSelector k)).eval x)) s) :
    CoefficientRankAtMost (batchProductCoefficients h m n m) (6*(2*(s+h*m)+1)) := by
  let f := twiceAntiderivative (labelSelector k)
  have H := gradient_rank (centered labels f) left right test (partialY labels f)
    (centered_df labels f hi hj hw hp) (centered_zero labels f) (derivative_y labels f)
  have he : (fun e : BatchCoefficientCoordinates h m n m =>
      deriv (leftSlope (partialY labels f e.1 e.2.1 e.2.2)) 0) =
      batchProductCoefficients h m n m := by
    funext e
    exact partialY_coefficients labels hl _ _ _
  rwa [he] at H

def rankFactor (r : ℕ) := 12*kernelFactor r + 30

/-- Proposition 5.2. The label capacity and both separate row counts are
checked before the circuit is specialized. -/
theorem direct_sum_inside {U : Set (Data (Inputs N d))} (hN : 2 ≤ N)
    (hr : Even r) (hr' : 2 ≤ r) (ho : IsOpen U) (hu : U.Nonempty)
    (hc : EAC U (attention N d r) s)
    (hi : h*m ≤ N) (hj : h*n ≤ N) (hw : D+2*m ≤ d) (hl : h ≤ D.choose (r-2)) :
    CoefficientRankAtMost (batchProductCoefficients h m n m) (rankFactor r * s) := by
  obtain ⟨labels,hlabels⟩ := exists_selectorLabels (Fin h) (D := D) (k := r-2) (by simpa)
  have hdeg : (twiceAntiderivative (labelSelector (r-2))).natDegree ≤ r := by
    have h1 := natDegree_twiceAntiderivative_le (labelSelector (r-2))
    have h2 := natDegree_labelSelector_le (r-2)
    omega
  have hK := local_kernel hN hr (by omega) ho hu hc _ hdeg
  apply rank_mono (rank_bound labels hlabels hi hj hw hK)
  obtain ⟨z,hz⟩ := hu
  have hf := attention_fanin hN hr (by omega) (ho.mem_nhds hz) hc
  unfold rankFactor
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

end MatrixComplexity.ExactPolynomialAttention.Selectors
