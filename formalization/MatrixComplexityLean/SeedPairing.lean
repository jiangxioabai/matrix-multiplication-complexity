import MatrixComplexityLean.SeedGraph

/-! # Adjoint maps detect the same number of diverging directions -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Lens

variable {K : Type} [RCLike F] [Field K] {L : Lens F K}
variable {x y : K} {a b : F}

variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C]

def basisV (K : Type) [Field K] (i : I) (j : I) : K := if i=j then 1 else 0

def dp (x y : I → K) := ∑ i, x i * y i
theorem dp_comm (x y : I → K) : dp x y = dp y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

@[simp] theorem dp_basis (x : I → K) (i : I) : dp x (basisV K i) = x i := by
  simp [dp,basisV,mul_ite]

@[simp] theorem basis_dp (x : I → K) (i : I) : dp (basisV K i) x = x i := by
  rw [dp_comm,dp_basis]

theorem ext_dp {x y : I → K} (h : ∀ z, dp x z = dp y z) : x=y := by
  funext i
  simpa using h (basisV K i)

def dotDual (x : I → K) : Module.Dual K (I → K) where
  toFun y := dp x y
  map_add' f g := by simp [dp,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    simp [dp,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

def dualMap (K I : Type) [Field K] [Fintype I] : (I → K) →ₗ[K] Module.Dual K (I → K) where
  toFun := dotDual
  map_add' f g := by ext y; simp [dotDual,dp,add_mul,Finset.sum_add_distrib]
  map_smul' c f := by ext y; simp [dotDual,dp,Finset.mul_sum,mul_assoc]

theorem ann_bound (U V : Submodule K (I → K)) (h : ∀ x ∈ U, ∀ y ∈ V, dp x y = 0) :
    Module.finrank K U + Module.finrank K V ≤ size I := by
  have hi : Function.Injective (dualMap K I) :=
    fun x y he => ext_dp fun z => LinearMap.congr_fun he z
  have hm : U.map (dualMap K I) ≤ V.dualAnnihilator := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (h x hx)
  have hr := Submodule.finrank_mono hm
  rw [← (Submodule.equivMapOfInjective (dualMap K I) hi U).finrank_eq] at hr
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  rw [Module.finrank_pi] at he
  unfold size
  omega

theorem ext_sum (x : I → K) : ∑ i, x i • basisV K i = x := by
  funext j
  simp [Finset.sum_apply,basisV,mul_ite]

def adj (M : MapV K I J) : MapV K J I where
  toFun w i := dp (M (basisV K i)) w
  map_add' f g := by ext; simp [dp,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    ext; simp [dp,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem adj_spec (M : MapV K I J) (x : I → K) (y : J → K) :
    dp (M x) y = dp x (adj M y) := by
  change _ = ∑ i, x i * dp (M (basisV K i)) y
  conv_lhs => rw [← ext_sum x,map_sum]
  simp only [adj,LinearMap.coe_mk,dp,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem adj_adj (M : MapV K I J) : adj (adj M) = M := by
  apply LinearMap.ext
  intro x
  funext i
  change dp (adj M (basisV K i)) x = M x i
  rw [dp_comm,← adj_spec,dp_basis]

theorem near_dp {x y : I → K} {a b : I → F} (hx : ∀ i, L.Near (x i) (a i))
    (hy : ∀ i, L.Near (y i) (b i)) : L.Near (dp x y) (dp a b) :=
  near_sum _ fun i _ => (hx i).mul (hy i)

theorem small_dp {x y : I → K} (hx : ∀ i, L.Small (x i)) (hy : ∀ i, L.Limited (y i)) :
    L.Small (dp x y) := small_sum _ fun i => (hx i).times (hy i)

theorem count_le_adj (L : Lens F K) (M : MapV K I J) : L.count M ≤ L.count (adj M) := by
  have h := L.rank_sum (adj M)
  have hb : Module.finrank F (L.detected M) + Module.finrank F (L.safe (adj M)) ≤ size J := by
    apply ann_bound
    rintro x ⟨u,hu,hx⟩ y ⟨v,hv,hy⟩
    have ht := near_dp hx hv
    rw [adj_spec] at ht
    exact ht.unique (small_dp hu hy)
  unfold count at *
  omega

theorem adj_count (L : Lens F K) (M : MapV K I J) : L.count (adj M) = L.count M := by
  have h := L.count_le_adj (adj M)
  rw [adj_adj] at h
  exact le_antisymm h (L.count_le_adj M)

end Lens

end MatrixComplexity.LimitedRandomness
