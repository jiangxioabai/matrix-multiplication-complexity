import MatrixComplexityLean.PrecisionMinors

/-!
# Laplace expansion along the added row and column

Expanding along the first row gives integer null vectors. Expanding
along the first column expresses any complex null vector in their span.
-/

noncomputable section
namespace MatrixComplexity.AttentionPrecision.Hessian.Minors

open Matrix
open scoped BigOperators

variable {U V : Type} [Fintype V] [DecidableEq V] {r A T : ℕ}
  (B : U → V → ℕ) (f : Fin r → U) (g : Fin r → V)

theorem right (i : U) (j : V) :
    (∑ k, (edge B f g j k).det * (B i k : ℤ)) =
      (sub B (more i f) (more j g)).det := by
  let M := sub B (more i f) (more j g)
  have ht (k : V) (b : Fin (r+1)) :
      (edge B f g j k).submatrix Fin.succ b.succAbove =
      M.submatrix Fin.succ b.succAbove := by
    ext u v
    simp [M,sub,edge,row]
  change _ = M.det
  simp only [det_succ_row_zero, ht, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  have he (k : V) : edge B f g j k 0 b = if k = more j g b then 1 else 0 := rfl
  simp [he,M,sub,mul_ite,ite_mul,mul_right_comm]

theorem left (c : V → ℂ) (hc : ∀ i, ∑ j, c j * (B i j : ℂ) = 0) (k : V) :
    (∑ j, c j * ((edge B f g j k).det : ℂ)) = c k * ((sub B f g).det : ℂ) := by
  let M := edge B f g k k
  have ht (j : V) (a : Fin (r+1)) :
      (edge B f g j k).submatrix a.succAbove Fin.succ =
      M.submatrix a.succAbove Fin.succ := by
    ext u v
    simp [M,edge]
  have h0 : M.submatrix Fin.succ Fin.succ = sub B f g := by
    ext u v
    simp [M,sub,edge,row]
  simp only [det_succ_column_zero,ht,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,
    Int.cast_one,Finset.mul_sum]
  rw [Finset.sum_comm,Fin.sum_univ_succ]
  have hz (a : Fin r) :
      (∑ j, c j * ((-1:ℂ)^a.succ.val * (edge B f g j k a.succ 0:ℂ) *
        ((M.submatrix a.succ.succAbove Fin.succ).det:ℂ))) = 0 := by
    have he (j : V) : edge B f g j k a.succ 0 = (B (f a) j:ℤ) := by simp [edge,row]
    simp only [he,Int.cast_natCast]
    rw [show (0:ℂ) = (-1:ℂ)^a.succ.val * (∑ j, c j * (B (f a) j:ℂ)) *
        ((M.submatrix a.succ.succAbove Fin.succ).det:ℂ) by rw [hc,mul_zero,zero_mul],
      Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [hz,Finset.sum_const_zero,add_zero]
  have he (j : V) : edge B f g j k 0 0 = if k=j then 1 else 0 := rfl
  simp [he,Fin.succAbove_zero,h0,ite_mul,mul_ite]

end MatrixComplexity.AttentionPrecision.Hessian.Minors
