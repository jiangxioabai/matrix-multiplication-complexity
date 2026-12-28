import MatrixComplexityLean.TopOrthant

/-! # Split free thresholds and separated affine perturbations -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


abbrev SplitBase (I J L : Type) := Triple I J L
abbrev Split (I J L : Type) := SplitBase I J L ⊕ L

def threshold (T : Tensor I J L) (q : Data (SplitBase I J L)) : Data L :=
  joinedValue T (q ∘ Sum.inl) - q ∘ Sum.inr

def splitPoly (T : Tensor I J L) :
    Split I J L → MvPolynomial (L ⊕ SplitBase I J L) ℝ
  | .inl u => MvPolynomial.X (.inr u)
  | .inr k =>
    (∑ i, ∑ j, MvPolynomial.C (T (i,j,k)) * MvPolynomial.X (.inr (.inl (.inl i))) *
      MvPolynomial.X (.inr (.inl (.inr j)))) - MvPolynomial.X (.inr (.inr k)) +
      MvPolynomial.X (.inl k)

def splitChart (T : Tensor I J L) (w : X → Wire (Split I J L)) (x : X) :=
  Wire.subst (splitPoly T) (w x)

theorem split_value (T : Tensor I J L) (w : X → Wire (Split I J L))
    (u : Data (SplitBase I J L)) (s : Data L) :
    polynomialInputValue (splitChart T w) (Sum.elim s u) =
      Wire.encode w u (threshold T u + s) := by
  have he : polynomialInputValue (splitPoly T) (Sum.elim s u) =
      Sum.elim u (threshold T u + s) := by
    funext x
    cases x <;> simp [polynomialInputValue,splitPoly,threshold,joinedValue,bilinearValue]
  funext x
  exact (Wire.evaluate _ _ _).trans (congrArg (fun v => Wire.read v (w x)) he)

variable [DecidableEq I] [DecidableEq J]

def uDir (T : Tensor I J L) (q : Data (SplitBase I J L)) (i : I) : Data (Triple I J L) :=
  tangentLeft T (q ∘ Sum.inl) i
def vDir (j : J) : Data (Triple I J L) :=
  Sum.elim (rightDir j) 0
def qDir (T : Tensor I J L) (q : Data (SplitBase I J L)) (i : I) : Data (Split I J L) :=
  Sum.elim (uDir T q i) 0
def wDir (T : Tensor I J L) (q : Data (SplitBase I J L)) (j : J) : Data (Split I J L) :=
  Sum.elim (vDir j) (deltaRight T (q ∘ Sum.inl) j)

theorem split_slice (T : Tensor I J L) (w : X → Wire (Split I J L))
    (q : Data (SplitBase I J L)) (s : Data L) (i : I) (j : J) (a b : ℝ) :
    polynomialInputValue (splitChart T w)
      (Sum.elim (s - (a*b) • (fun k => T (i,j,k))) (q + b • vDir j + a • uDir T q i)) =
      fun x => polynomialInputValue (splitChart T w) (Sum.elim s q) x +
        a * Wire.slope (qDir T q i) (w x) + b * Wire.slope (wDir T q j) (w x) := by
  rw [split_value,split_value]
  funext x
  unfold Wire.encode
  rw [← Wire.expand]
  apply congrArg (fun z => Wire.read z (w x))
  have hc : (q + b • vDir j + a • uDir T q i) ∘ Sum.inl =
      q ∘ Sum.inl + b • rightDir j + a • leftDir i := rfl
  funext y
  cases y <;> simp only [threshold,hc,joined_expansion,Pi.add_apply,Pi.sub_apply,Sum.elim_inr] <;>
    simp only [qDir,wDir,uDir,vDir,tangentLeft,
    Sum.elim_inl,Sum.elim_inr,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    Function.comp_apply,Pi.zero_apply] <;> ring

def Separated (side : X → Bool) (w : X → Wire (Split I J L)) :=
  ∀ (T : Tensor I J L) (q : Data (SplitBase I J L)) (a : X),
    (side a = false → ∀ i, Wire.slope (qDir T q i) (w a) = 0) ∧
    (side a = true → ∀ j, Wire.slope (wDir T q j) (w a) = 0)

end MatrixComplexity.BatchedTop1
