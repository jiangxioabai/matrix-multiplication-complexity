import MatrixComplexityLean.SeedMV

/-! # Normalizing two row and two column directions -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

namespace Geometry

namespace Double

variable {M N : Zed p q → ℝ} {E : MapV ℝ (Fin 2) (Fin p)} {F : MapV ℝ (Fin 2) (Fin q)}

def block2 (E : MapV ℝ (Fin 2) (Fin p)) (F : MapV ℝ (Fin 2) (Fin q))
    (M : Zed p q → ℝ) := (adj E).comp ((mv M).comp F)

def pair (i j : I) : MapV ℝ (Fin 2) I :=
  (LinearMap.proj 0).smulRight (basisV ℝ i) + (LinearMap.proj 1).smulRight (basisV ℝ j)

theorem pair_adj (i j : I) (x : I → ℝ) : adj (pair i j) x = duo (x i) (x j) := by
  have h1 : pair i j (basisV ℝ 0) = basisV ℝ i := by simp [pair,basisV]
  have h2 : pair i j (basisV ℝ 1) = basisV ℝ j := by simp [pair,basisV]
  apply two_ext
  · change dp _ x = _
    rw [h1,basis_dp,duo_zero]
  · change dp _ x = _
    rw [h2,basis_dp,duo_one]

theorem normalize (hm : ¬rankOne M) :
    ∃ (E : MapV ℝ (Fin 2) (Fin p)) (F : MapV ℝ (Fin 2) (Fin q)),
      block2 E F M = LinearMap.id := by
  unfold rankOne at hm
  push Not at hm
  obtain ⟨i,k,j,l,h⟩ := hm
  let B := block2 (pair i k) (pair j l) M
  have he : det B ≠ 0 := by
    have h1 : pair j l (duo 1 0) = basisV ℝ j := by simp [pair]
    have h2 : pair j l (duo 0 1) = basisV ℝ l := by simp [pair]
    simp only [B,det,block2,LinearMap.comp_apply,h1,h2,mv_basis,pair_adj,duo_zero,duo_one]
    apply sub_ne_zero.mpr
    rw [mul_comm (col j M k)]
    exact h
  refine ⟨pair i k,(pair j l).comp (solve B),LinearMap.ext fun x => ?_⟩
  exact solves he x

theorem block2_smul (E : MapV ℝ (Fin 2) (Fin p)) (F : MapV ℝ (Fin 2) (Fin q))
    (M : Zed p q → ℝ) (t : ℝ) : block2 E F (t • M) = t • block2 E F M := by
  apply LinearMap.ext; intro x
  simp [block2,mv_smul]

theorem block2_add (E : MapV ℝ (Fin 2) (Fin p)) (F : MapV ℝ (Fin 2) (Fin q))
    (M N : Zed p q → ℝ) : block2 E F (M+N) = block2 E F M + block2 E F N := by
  apply LinearMap.ext; intro x
  simp [block2,mv_add]

theorem block2_adj (E : MapV ℝ (Fin 2) (Fin p)) (F : MapV ℝ (Fin 2) (Fin q))
    (M : Zed p q → ℝ) (x : V2) :
    adj F (adj (mv M) (E x)) = adj (block2 E F M) x := by
  rw [block2,adj_comp,adj_comp,adj_adj]; rfl

theorem bounded_two (h : det (block2 E F M) ≠ 0) : ¬rankOne M := by
  intro hm
  let P := fun v => adj E (mv M (F v))
  have hz (x y) (i j : Fin p) : mv M x i * mv M y j = mv M y i * mv M x j := by
    simp only [mval,dp,Finset.sum_mul,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    change M (i,l)*x l*(M (j,k)*y k) = M (i,k)*y k*(M (j,l)*x l)
    linear_combination x l*y k * hm i j l k
  have he (x y) : P x 0 * P y 1 = P y 0 * P x 1 := by
    simp only [P,adj,LinearMap.coe_mk,AddHom.coe_mk,dp,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    first | linear_combination E (basisV ℝ 0) i * E (basisV ℝ 1) j * hz (F x) (F y) i j
          | linear_combination E (basisV ℝ 0) j * E (basisV ℝ 1) i * hz (F x) (F y) j i
  apply h
  apply sub_eq_zero.mpr
  exact (he _ _).trans (mul_comm _ _)

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
