import MatrixComplexityLean.TrafficBuffer
import MatrixComplexityLean.TrafficProducts

/-! # Transposing finite updates, with an unchanged identity off each phase -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

abbrev Table (X : Type) := Scalar X → ℝ
abbrev Sweep (X Y : Type) := Data Y → Table X →ₗ[ℝ] Table X
abbrev Test (X Y : Type) := Data Y → Table X →ₗ[ℝ] ℝ
variable {A B : Finset (Scalar X)} {D : Scalar X → Scalar X → Scalar Y}
  {Q : Task Y Z} {ρ : Data Y → Data X}

def sweep (A B : Finset (Scalar X)) (D : Scalar X → Scalar X → Scalar Y) : Sweep X Y :=
  fun z =>
  { toFun := fun v f => if f ∈ B then ∑ i ∈ A, D f i z * v i else v f
    map_add' := by
      intro x y;funext f
      by_cases h : f ∈ B <;> simp [h,mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro c x;funext f
      by_cases h : f ∈ B <;> simp [h,Finset.mul_sum,mul_left_comm] }

def testAt (L : Test X Y) (f : Scalar X) : Scalar Y := fun z => L z (spike f)
def back (F : Sweep X Y) (L : Test X Y) : Test X Y := fun z => (L z).comp (F z)

theorem sweep_spike (A B : Finset (Scalar X)) (D : Scalar X → Scalar X → Scalar Y)
    (z : Data Y) (i : Scalar X) :
    sweep A B D z (spike i) = (if i ∈ B then 0 else spike i) +
      (if i ∈ A then ∑ f ∈ B, D f i z • spike f else 0) := by
  funext g
  simp only [sweep,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,ite_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,spike,mul_ite,mul_one,mul_zero]
  by_cases hi : i ∈ A <;> by_cases hg : g ∈ B <;> by_cases e : i = g
  all_goals simp_all

theorem pull_weights (L : Test X Y) (i : Scalar X) :
    testAt (back (sweep A B D) L) i =
      (if i ∈ B then 0 else testAt L i) +
      (if i ∈ A then (fun z => ∑ f ∈ B, D f i z * testAt L f z) else 0) := by
  funext z
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
    simp [back,testAt,sweep_spike,ha,hb,map_sum]

theorem Keep.after {M N R : Set (Scalar Y)} {f : Scalar Y} (h : Keep Q M k N)
    (hN : Small N n) (he : M ⊆ R) (hf : Local Q (R ∪ N) m f) :
    Local Q R (max k (n+m)) f := by
  intro S s hS hs hm
  obtain ⟨W,hw,hh⟩ := h S s (he.trans hS) hs (by omega)
  obtain ⟨Y,hy,hY⟩ := hf W (s+n) (by rw [hh]; exact union_subset_union hS Subset.rfl)
    (by rw [hh];exact hs.union hN) (by omega)
  have h' : insert f S.fast ⊆ Y.fast := by rw [hY,hh];grind
  exact ⟨_,(hw.trans hy).snoc (.drop h'),rfl⟩

end MatrixComplexity.Communication
