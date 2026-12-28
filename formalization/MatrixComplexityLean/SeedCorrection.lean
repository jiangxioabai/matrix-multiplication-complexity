import MatrixComplexityLean.SeedVariation

/-! # Inverting a near-identity derivative on bounded vectors -/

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

variable [RCLike F] {L : Lens F K}
def chart (D : I → Motion K) (x : I → K) : MapV K I I where
  toFun a j := ∑ i, a i * D i (x j)
  map_add' x y := by ext; simp [add_mul,Finset.sum_add_distrib]
  map_smul' c y := by ext; simp [Finset.mul_sum,mul_assoc]

variable {D : I → Motion K} {x : I → K}

def IdentityLimit (L : Lens F K) (D : I → Motion K) (x : I → K) :=
  ∀ i j, L.Near (D i (x j)) (basisV F i j)

theorem IdentityLimit.apply (h : IdentityLimit L D x) {a : I → K} {b : I → F}
    (ha : ∀ i, L.Near (a i) (b i)) (j : I) :
    L.Near (chart D x a j) (b j) := by
  have he := near_sum Finset.univ fun i _ => (ha i).mul (h i j)
  simpa [basisV,mul_ite] using! he

theorem IdentityLimit.pivot (h : IdentityLimit L D x) {a : I → K} (ha : a ≠ 0) :
    ∃ j, a j ≠ 0 ∧ (∀ i, L.Limited (a i/a j)) ∧ L.Near ((a j)⁻¹ * chart D x a j) 1 := by
  have he : ∃ i ∈ Finset.univ, a i ≠ 0 := by
    by_contra! hc
    exact ha (funext fun i => hc i (Finset.mem_univ _))
  obtain ⟨j,_,hj,hb⟩ := L.maximum a Finset.univ he
  have hu := fun i => hb i (Finset.mem_univ _)
  refine ⟨j,hj,hu,?_⟩
  choose b h' using hu
  have hn : b j = 1 := (h' j).unique (by rw [div_self hj]; exact L.near_one)
  have hv : ∀ i, L.Near (((a j)⁻¹ • a) i) (b i) :=
    fun i => by simpa only [Pi.smul_apply,smul_eq_mul,div_eq_inv_mul] using h' i
  simpa only [map_smul,Pi.smul_apply,smul_eq_mul,hn] using h.apply hv j

theorem IdentityLimit.inverse (h : IdentityLimit L D x) {u : I → K} (hu : TameVec L u) :
    ∃ a : I → K, TameVec L a ∧ (Motion.combine D a).vec x = u := by
  have hi : Function.Injective (chart D x) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ht
    obtain ⟨i,_,_,hc⟩ := h.pivot ht
    rw [ha,Pi.zero_apply,mul_zero] at hc
    exact one_ne_zero (hc.unique L.small_zero)
  obtain ⟨a,ha⟩ := (LinearMap.injective_iff_surjective.mp hi) u
  refine ⟨a,?_,ha⟩
  by_cases h0 : a=0
  · subst a
    exact fun _ => L.small_zero.limited
  obtain ⟨j,hj,hb,hc⟩ := h.pivot h0
  rw [ha] at hc
  have he : L.Limited (a j) := by
    rcases L.limit (a j) with hm|hm
    · exact hm
    · exact (one_ne_zero (hc.unique (Near.times hm (hu j)))).elim
  intro i
  simpa only [div_mul_cancel₀ _ hj] using (hb i).mul he

theorem RegularMotion.combine (hr : ∀ i, RegularMotion L (D i))
    {a : I → K} (ha : TameVec L a) : RegularMotion L (Motion.combine D a) where
  small := fun x hx => small_sum _ fun i => ((hr i).small _ hx).left (ha i)
  limited := fun x hx => limited_sum _ fun i => (ha i).mul ((hr i).limited _ hx)

end MatrixComplexity.LimitedRandomness
