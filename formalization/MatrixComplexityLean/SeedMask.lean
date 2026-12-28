import MatrixComplexityLean.SeedBlock

/-! # Locality of the block projections of the pullback -/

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

def mask (S : Finset (Fin d)) : MapV ℝ (XY p d q) (XY p d q) where
  toFun x i := if block i ∈ S then 0 else x i
  map_add' a b := by ext i; by_cases h : block i ∈ S <;> simp [h]
  map_smul' a b := by ext i; by_cases h : block i ∈ S <;> simp [h]

def same (S : Finset (Fin d)) (x y : XY p d q → ℝ) := ∀ i, block i ∉ S → x i = y i

def cut (L : MapV ℝ (XYZ p d q) I) (S : Finset (Fin d)) (u : XY p d q → ℝ) :=
  (mask S).comp (pull L u)

variable {W H : SpaceV (Zed p q)} {S T : Finset (Fin d)} {k : Fin d}
  {u v : XY p d q → ℝ} {L : MapV ℝ (XYZ p d q) I}

theorem same.mono (h : same S u v) (hs : S ⊆ T) : same T u v :=
  fun i hi => h i (fun he => hi (hs he))

theorem cut_empty : cut L ∅ u = pull L u := by ext; simp [cut,mask]

theorem mask_mask (h : S ⊆ T) (u : XY p d q → ℝ) : mask T (mask S u) = mask T u := by
  funext i
  by_cases ht : block i ∈ T
  · simp [mask,ht]
  · simp [mask,ht,mt (@h _) ht]

theorem mask_pane (h : k ∉ S) (x : (Fin p → ℝ) × (Fin q → ℝ)) :
    mask S (pane k x) = pane k x := by
  funext i
  rcases i with ⟨a,b⟩|⟨b,a⟩ <;>
    by_cases e : k=b <;> simp [mask,pane,block,e] <;> simp_all

theorem mask_kill (h : k ∈ S) (x : (Fin p → ℝ) × (Fin q → ℝ)) :
    mask S (pane k x) = 0 := by
  funext i
  rcases i with ⟨a,b⟩|⟨b,a⟩ <;>
    by_cases e : k=b <;> simp [mask,pane,block,e] <;> simp_all

theorem same.deriv (h : same S u v) (i : XY p d q) (hi : block i ∉ S) :
    jacobian u (basisV ℝ i) = jacobian v (basisV ℝ i) := by
  funext j
  change prod2 u (basisV ℝ i) j = prod2 v (basisV ℝ i) j
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ S
  · have h1 : i ≠ Sum.inl (j.1,a) := fun e => hi (e.symm ▸ ha)
    have h2 : i ≠ Sum.inr (a,j.2) := fun e => hi (e.symm ▸ ha)
    simp [basisV,h1,h2]
  · rw [h (.inl (j.1,a)) ha,h (.inr (a,j.2)) ha]

theorem same.cut_eq (h : same S u v) : cut L S u = cut L S v := by
  apply LinearMap.ext
  intro x
  funext i
  by_cases hi : block i ∈ S
  · simp [cut,mask,hi]
  · simp only [cut,mask,LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,if_neg hi]
    have he : slope L u (basisV ℝ i) = slope L v (basisV ℝ i) := by
      change L (Sum.elim _ (jacobian u _)) = L (Sum.elim _ (jacobian v _))
      rw [h.deriv i hi]
    exact congrArg (fun y => dp y x) he

theorem cut_cont (L : MapV ℝ (XYZ p d q) I) (S : Finset (Fin d)) (x : I → ℝ) :
    Continuous (fun u => cut L S u x) :=
  (mask S).continuous_of_finiteDimensional.comp (pull_cont L x)

end Geometry

end MatrixComplexity.LimitedRandomness
