import MatrixComplexityLean.TopModel

/-! # Polynomial charts with affine tangent slices -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]

abbrev Tensor (I J L : Type) := I × (J × L) → ℝ
abbrev Triple (I J L : Type) := (I ⊕ J) ⊕ L

inductive Wire (A : Type)
  | fixed (c : ℝ)
  | take (a : A)
  | neg (a : A)

namespace Wire

def read (x : Data A) : Wire A → ℝ
  | fixed c => c
  | take a => x a
  | neg a => -x a

def slope (x : Data A) : Wire A → ℝ
  | fixed _ => 0
  | take a => x a
  | neg a => -x a

def subst {V : Type} (p : A → MvPolynomial V ℝ) : Wire A → MvPolynomial V ℝ
  | fixed c => MvPolynomial.C c
  | take a => p a
  | neg a => -(p a)

def encode (w : X → Wire (A ⊕ L)) (u : Data A) (z : Data L) : Data X :=
  fun x => read (Sum.elim u z) (w x)

theorem encode_continuous (w : X → Wire (A ⊕ L)) :
    Continuous (fun p : Data A × Data L => encode w p.1 p.2) := by
  apply continuous_pi
  intro i
  unfold encode
  rcases w i with c | (j|j) | (j|j) <;> simp only [read,Sum.elim_inl,Sum.elim_inr] <;> fun_prop

theorem evaluate {V : Type} (p : A → MvPolynomial V ℝ) (u : Data V) (w : Wire A) :
    MvPolynomial.eval u (subst p w) = read (polynomialInputValue p u) w := by
  cases w <;> simp [subst,read,polynomialInputValue]

theorem expand (w : Wire A) (u l r : Data A) (a b : ℝ) :
    read (fun i => u i + a * l i + b * r i) w = read u w + a * slope l w + b * slope r w := by
  cases w <;> simp [read,slope] <;> ring

end Wire

def jointPoly (T : Tensor I J L) : Triple I J L → MvPolynomial (L ⊕ (I ⊕ J)) ℝ
  | .inl u => MvPolynomial.X (.inr u)
  | .inr k =>
      (∑ i, ∑ j, MvPolynomial.C (T (i,j,k)) * MvPolynomial.X (.inr (.inl i)) *
        MvPolynomial.X (.inr (.inr j))) + MvPolynomial.X (.inl k)

def chartOf (T : Tensor I J L) (w : X → Wire (Triple I J L)) (x : X) :=
  Wire.subst (jointPoly T) (w x)

theorem chart_value (T : Tensor I J L) (w : X → Wire (Triple I J L))
    (u : Data (I ⊕ J)) (s : Data L) :
    polynomialInputValue (chartOf T w) (Sum.elim s u) =
      Wire.encode w u (joinedValue T u + s) := by
  have he : polynomialInputValue (jointPoly T) (Sum.elim s u) =
      Sum.elim u (joinedValue T u + s) := by
    funext x
    cases x <;> simp [polynomialInputValue,jointPoly,joinedValue,bilinearValue]
  funext x
  exact (Wire.evaluate _ _ _).trans (congrArg (fun v => Wire.read v (w x)) he)

variable [DecidableEq I] [DecidableEq J]

def leftDir (i : I) : Data (I ⊕ J) := Pi.single (Sum.inl i) 1
def rightDir (j : J) : Data (I ⊕ J) := Pi.single (Sum.inr j) 1
def deltaLeft (T : Tensor I J L) (u : Data (I ⊕ J)) (i : I) (k : L) :=
  ∑ j, T (i,j,k) * u (.inr j)
def deltaRight (T : Tensor I J L) (u : Data (I ⊕ J)) (j : J) (k : L) :=
  ∑ i, T (i,j,k) * u (.inl i)

theorem joined_expansion (T : Tensor I J L) (u : Data (I ⊕ J)) (i : I) (j : J) (a b : ℝ) (k : L) :
    joinedValue T (u + b • rightDir j + a • leftDir i) k =
      joinedValue T u k + a * deltaLeft T u i k + b * deltaRight T u j k + a*b*T (i,j,k) := by
  let f (l : I) (r : J) := T (l,r,k)
  have he (l : I) (r : J) :
      T (l,r,k) * (u + b • rightDir j + a • leftDir i : Data (I ⊕ J)) (.inl l) *
        (u + b • rightDir j + a • leftDir i : Data (I ⊕ J)) (.inr r) =
      f l r * u (.inl l) * u (.inr r) +
      (if l = i then a * (f l r * u (.inr r)) else 0) +
      (if r = j then b * (f l r * u (.inl l)) else 0) +
      (if l = i then if r = j then a*b*f l r else 0 else 0) := by
    simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul,leftDir,rightDir,Pi.single_apply]
    simp
    split_ifs <;> ring
  unfold joinedValue bilinearValue deltaLeft deltaRight
  simp only [Function.comp_apply,he,Finset.sum_add_distrib,← Finset.ite_sum_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.mul_sum,f]

def tangentLeft (T : Tensor I J L) (u : Data (I ⊕ J)) (i : I) :=
  Sum.elim (leftDir (J := J) i) (deltaLeft T u i)
def tangentRight (T : Tensor I J L) (u : Data (I ⊕ J)) (j : J) :=
  Sum.elim (rightDir (I := I) j) (deltaRight T u j)

theorem chart_slice (T : Tensor I J L) (w : X → Wire (Triple I J L))
    (u : Data (I ⊕ J)) (s : Data L) (i : I) (j : J) (a b : ℝ) :
    polynomialInputValue (chartOf T w)
      (Sum.elim (s - (a*b) • (fun k => T (i,j,k))) (u + b • rightDir j + a • leftDir i)) =
      fun x => polynomialInputValue (chartOf T w) (Sum.elim s u) x +
        a * Wire.slope (tangentLeft T u i) (w x) + b * Wire.slope (tangentRight T u j) (w x) := by
  rw [chart_value,chart_value]
  funext x
  unfold Wire.encode
  rw [← Wire.expand]
  apply congrArg (fun z => Wire.read z (w x))
  funext y
  cases y <;> simp only [tangentLeft,tangentRight,Sum.elim_inl,Sum.elim_inr,
    joined_expansion,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] <;> ring

end MatrixComplexity.BatchedTop1
