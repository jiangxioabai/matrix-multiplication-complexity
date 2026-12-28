import MatrixComplexityLean.SeedTranslation

/-! # Adding the output derivatives of the stationary paths -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

structure Joint (L : Lens ℝ K) (p d q : ℕ) (m : A → ℕ) where
  u : XY p d q → K
  w : Zed p q → K
  v : A → XY p d q → K
  e : Zed p q → K
  E : A → Energy K (XYZ p d q)
  U : XY p d q → Motion K
  W : Zed p q → Motion K
  du : ∀ i, (U i).vec u = basisV K i
  dw : ∀ j, (W j).vec w = basisV K j
  wu : ∀ j, (W j).vec u = 0
  ru : ∀ i, RegularMotion L (U i)
  rw' : ∀ i, RegularMotion L (W i)
  tv : ∀ i, Tiny L (v i)
  te : Tiny L e
  path : ∀ i x, dp (E i).g (base (jacobian (u + v i)) x) = dp (v i) x
  common : ∀ j, ∑ i, (E i).g (.inr j) = w j
  left : ∀ i a, Varies (E i) (Motion.combine U a)
    ((Motion.combine U a).vec (translate (u + v i) e))
  right : ∀ i j, Varies (E i) (W j) ((W j).vec (translate (u + v i) e))
  hess : ∀ i, linearSize (E i).H ≤ 3*m i
  third : ∀ i, Terms (E i).T (4*m i)

variable {L : Lens ℝ K} {m : A → ℕ}

namespace Joint

variable (c : Joint L p d q m)

def measure (i : A) := merge (vertical (c.E i)) (cross (c.E i) (jacobian (c.u + c.v i)))

def speed (j : Zed p q) (i : A) :=
  Sum.elim ((c.W j).vec c.e) ((c.W j).vec (c.u + c.v i))

theorem move (i : A) : Moving L (c.E i) (jacobian (c.u + c.v i)) prod2 := by
  refine correct_coordinates ?_ c.te c.ru (fun x hx => ?_) (c.left i)
  · intro a j
    have hu : L.Near ((c.U a).vec c.u j) (basisV ℝ a j) := by
      rw [c.du]
      by_cases h : a = j
      · simpa [basisV,h] using L.near_one
      · simpa [basisV,h] using L.small_zero
    simpa using hu.add ((c.tv i).derive (c.ru a) j)
  · rw [c.path]
    exact (c.tv i).dot hx

theorem slow (j : Zed p q) (i : A) : Tiny L (c.speed j i) := by
  intro k
  cases k with
  | inl k => exact c.te.derive (c.rw' j) k
  | inr k =>
    change L.Small ((c.W j).vec (c.u+c.v i) k)
    rw [Motion.vec_add,c.wu,zero_add]
    exact (c.tv i).derive (c.rw' j) k

theorem pairing (y : Zed p q → K) (j : Zed p q) (i : A) :
    dp (c.measure i y) (c.speed j i) =
    ∑ k, c.W j ((c.E i).g (.inr k)) * y k := by
  have he : dp ((c.W j).vec (c.E i).g) (zz (XY p d q) K (Zed p q) y) =
      ∑ k, c.W j ((c.E i).g (.inr k)) * y k := by
    simp [dp,Fintype.sum_sum_type,zz,merge]
  rw [← he,(c.right i j).grad,translated_diff,← Energy.form,Energy.swap,
    Energy.plus,cross_pair,vert_pair,add_comm]
  exact dp_split _ _ _ _

theorem total : p*q ≤ ∑ i, L.count (c.measure i) := by
  suffices size (Zed p q) ≤ ∑ i, L.count (c.measure i) by simpa [size,Zed] using this
  apply L.allocation _ c.speed c.slow
  intro y j
  simp_rw [c.pairing]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,← Motion.sum,c.common]
  exact (show dp ((c.W j).vec c.w) y = y j by rw [c.dw,basis_dp])

theorem allocate (c₀ : Joint L p d q m) (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) :
    ∃ h : A → ℕ, p*q ≤ ∑ i, h i ∧ ∀ i, Allocation p d q (h i) (m i) :=
  ⟨_, c₀.total, fun i => (c₀.move i).budget (c₀.third i) (c₀.hess i) hp hd hq⟩

end Joint

end MatrixComplexity.LimitedRandomness
