import MatrixComplexityLean.RidgePerturb
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-! # The exact matrix readouts and the square scaling limit -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]


variable {n d r : ℕ}

def matrixOf {F : Type} (x : IJ n d → F) : Design n d F := Matrix.of fun i j => x (i,j)

def entry (a : Fin n) (b : Fin d) : Scalar (IJ n d) :=
  fun x => predictor (matrixOf x) b a

def invEntry (a : Fin n) : Scalar (IJ n n) := fun x => (matrixOf x)⁻¹ a a

def fullRank (n : ℕ) : Set (Data (IJ n n)) := {x | IsUnit (matrixOf x).det}

theorem pos_gram (A : Design n d ℝ) : (gram A).PosDef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self A
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact Matrix.PosDef.one.add_posSemidef h

theorem gram_unit (A : Design n d ℝ) : IsUnit (gram A).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (pos_gram A).isUnit

theorem eval_entry [Algebra ℝ K] {U : Set (Data (IJ n d))} (A : Chart U K)
    {M : Design n d K} (h : ∀ i, inputs A i = M i.1 i.2) (hu : U.Nonempty)
    (a : Fin n) (b : Fin d) :
    A.val (entry a b) = predictor M b a := by
  let R := chartBridge A hu
  have hx : R.Mat matrixOf M := fun i j => ⟨on_input (i,j),h (i,j)⟩
  have hg : R.Mat (fun x => gram (matrixOf x)) (gram M) :=
    R.mat_one.add (hx.transpose.mul hx)
  have hi := hg.inv (fun x _ => (gram_unit _).ne_zero)
  exact ((hi.mul hx.transpose) b a).2

theorem eval_inverse [Algebra ℝ K] {U : Set (Data (IJ n n))} (A : Chart U K)
    {M : Sq n K} (h : ∀ i, inputs A i = M i.1 i.2) (hu : U.Nonempty)
    (hs : U ⊆ fullRank n) (a : Fin n) :
    A.val (invEntry a) = M⁻¹ a a := by
  let R := chartBridge A hu
  have hx : R.Mat matrixOf M := fun i j => ⟨on_input (i,j),h (i,j)⟩
  exact (hx.inv (fun x h => (show IsUnit _ from hs h).ne_zero) a a).2

theorem scalar_inv (A : Sq n K) {c : K} (hc : c ≠ 0) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  have hi : (c • (1 : Sq n K))⁻¹ = c⁻¹ • (1 : Sq n K) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,mul_inv_cancel₀ hc,one_smul]
  rw [show c • A = (c • (1 : Sq n K))*A by rw [Matrix.smul_mul,Matrix.one_mul],
    Matrix.mul_inv_rev,hi,Matrix.mul_smul,Matrix.mul_one]

variable [Algebra ℂ K]

theorem predictor_at {N : Place K} {A B : Design n d K}
    (ha : N.bridge.Mat (fun _ => A) B) (h : IsUnit (gram B).det) :
    N.bridge.Mat (fun _ => predictor A) (predictor B) :=
  ((N.bridge.mat_one.add (ha.transpose.mul ha)).inv h).mul ha.transpose

theorem scaled_predictor {N : Place K} {A B : Sq r K} {e : K} (he : e ≠ 0) (he0 : N.At e 0)
    (ha : N.bridge.Mat (fun _ => e • A) B) (h : IsUnit B.det) :
    N.bridge.Mat (fun _ => e⁻¹ • predictor A) B⁻¹ := by
  have hb : N.bridge.Mat (fun _ => (e*e) • (1 : Sq r K)) (0 : Sq r K) := by
    intro i j
    have ht : N.At ((1:Sq r K) i j) ((1:Sq r K) i j) := N.bridge.mat_one i j
    change N.At _ _
    simpa using (he0.mul he0).mul ht
  have hg : N.bridge.Mat (fun _ => (e*e) • gram A) (Bᵀ * B) := by
    have hh := hb.add (ha.transpose.mul ha)
    simpa only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,zero_add,
      gram,smul_add] using hh
  have ht : IsUnit Bᵀ.det := by rwa [Matrix.det_transpose]
  have hm : IsUnit (Bᵀ * B).det := by rw [Matrix.det_mul]; exact ht.mul h
  have hv := (hg.inv hm).mul ha.transpose
  simp only [scalar_inv _ (mul_ne_zero he he),Matrix.transpose_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,Matrix.mul_inv_rev,Matrix.nonsing_inv_mul_cancel_right _ _ ht] at hv
  rwa [show e * (e*e)⁻¹ = e⁻¹ by field_simp] at hv

theorem interior_fullRank (n : ℕ) :
    ∃ U : Set (Data (IJ n n)), IsOpen U ∧ IsPreconnected U ∧ U.Nonempty ∧ U ⊆ fullRank n := by
  let a : Data (IJ n n) := fun i => (1 : Sq n ℝ) i.1 i.2
  have ha : a ∈ fullRank n := by
    change IsUnit (1 : Sq n ℝ).det
    simp
  have ho : IsOpen (fullRank n) := by
    have hc : Continuous (fun x : Data (IJ n n) => (matrixOf x).det) := by
      simp only [Matrix.det_apply',matrixOf,Matrix.of_apply]
      fun_prop
    simpa only [fullRank,isUnit_iff_ne_zero] using isOpen_ne_fun hc (continuous_const (y:=(0 : ℝ)))
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ha)
  exact ⟨_,Metric.isOpen_ball,(convex_ball a ε).isPreconnected,
    ⟨a,Metric.mem_ball_self hε⟩,hh⟩

end MatrixComplexity.RidgePrediction
