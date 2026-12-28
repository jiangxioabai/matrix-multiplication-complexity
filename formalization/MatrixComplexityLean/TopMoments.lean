import MatrixComplexityLean.TopModel
import Mathlib.LinearAlgebra.Vandermonde

/-! # Leading Hankel minors, multiplicities and the exact rank of a moment matrix -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


open Matrix
open scoped Matrix

def choices (z : Data I) := Finset.univ.image z
def distinct (z : Data I) := (choices z).card

theorem distinct_le (z : Data I) : distinct z ≤ Fintype.card I :=
  Finset.card_image_le.trans (le_of_eq Finset.card_univ)

def node (z : Data I) (i : Fin (distinct z)) : ℝ := ((choices z).equivFin.symm i).val
def indexOf (z : Data I) (i : I) : Fin (distinct z) :=
  (choices z).equivFin ⟨z i, Finset.mem_image_of_mem z (Finset.mem_univ i)⟩

theorem node_inj (z : Data I) : Function.Injective (node z) :=
  Subtype.val_injective.comp (choices z).equivFin.symm.injective

@[simp] theorem node_index (z : Data I) (i : I) : node z (indexOf z i) = z i := by
  simp [node,indexOf]

theorem node_onto (z : Data I) (j : Fin (distinct z)) : ∃ i, indexOf z i = j := by
  obtain ⟨i,_,h⟩ := Finset.mem_image.mp ((choices z).equivFin.symm j).property
  exact ⟨i,node_inj z ((node_index z i).trans h)⟩

def moments (z : Data I) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of (fun i j => ∑ a, z a ^ (i.val + j.val))

def mult (z : Data I) (i : Fin (distinct z)) : ℝ :=
  ((Finset.univ.filter fun a => indexOf z a = i).card : ℝ)

theorem mult_bd (z : Data I) (i : Fin (distinct z)) :
    0 < mult z i ∧ mult z i ≤ Fintype.card I := by
  obtain ⟨a,ha⟩ := node_onto z i
  unfold mult
  constructor
  · exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a,by simp [ha]⟩)
  · exact_mod_cast Finset.card_le_univ _

def nodeMatrix (z : Data I) (k : ℕ) : Matrix (Fin (distinct z)) (Fin k) ℝ :=
  Matrix.of (fun i j => node z i ^ j.val)

theorem moments_factor (z : Data I) (k : ℕ) :
    moments z k = (nodeMatrix z k)ᵀ * diagonal (mult z) * nodeMatrix z k := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [moments, of_apply, Matrix.mul_diagonal, transpose_apply,
    nodeMatrix]
  rw [← Finset.sum_fiberwise Finset.univ (indexOf z)]
  apply Finset.sum_congr rfl
  intro t _
  trans ∑ _a ∈ Finset.univ.filter (fun a => indexOf z a = t), node z t ^ (i.val + j.val)
  · exact Finset.sum_congr rfl (fun a ha => by rw [← (Finset.mem_filter.mp ha).2,node_index])
  · simp [mult,pow_add]; ring

theorem moments_test (z : Data I) (k : ℕ) : (moments z k).det ≠ 0 ↔ k ≤ distinct z := by
  constructor
  · intro h
    have hr := rank_of_det_ne_zero h
    rw [moments_factor,Fintype.card_fin] at hr
    rw [← hr]
    exact (rank_mul_le_left _ _).trans (rank_le_width _)
  intro h
  let M : Matrix I (Fin k) ℝ := Matrix.of (fun a i => z a ^ i.val)
  have hm : moments z k = Mᵀ * M := by
    ext i j
    simp [moments,M,Matrix.mul_apply,pow_add]
  rw [hm,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit,
    ← coe_mulVecLin,← LinearMap.ker_eq_bot,ker_mulVecLin_transpose_mul_self,
    LinearMap.ker_eq_bot,coe_mulVecLin]
  let v := node z ∘ Fin.castLE h
  have hv := det_vandermonde_ne_zero_iff.mpr ((node_inj z).comp (Fin.castLE_injective h))
  have hi := mulVec_injective_iff_isUnit.mpr
    ((vandermonde v).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hv))
  intro a b hab
  apply hi
  funext i
  obtain ⟨u,hu⟩ := node_onto z (Fin.castLE h i)
  have he : v i = z u := by simp [v,← hu]
  simpa [mulVec,dotProduct,vandermonde_apply,he,M] using congrFun hab u

theorem moments_last (z : Data I) :
    (moments z (distinct z)).det = (∏ i, mult z i) * (vandermonde (node z)).det ^ 2 := by
  have he : nodeMatrix z (distinct z) = vandermonde (node z) := by
    ext; simp [nodeMatrix,vandermonde_apply]
  rw [moments_factor,he,det_mul,det_mul,det_diagonal,det_transpose]
  ring

end MatrixComplexity.BatchedTop1
