import MatrixComplexityLean.SeedTranslation
import MatrixComplexityLean.SeedGeneric

/-! # A product graph on an open set has full affine span over every extension -/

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

theorem adj_rank_bound (M : MapV K I J) : linearSize M ≤ linearSize (adj M) := by
  have h := ann_bound (LinearMap.range M) (LinearMap.ker (adj M)) (by
    rintro _ ⟨x,rfl⟩ y hy
    rw [adj_spec,LinearMap.mem_ker.mp hy,dp_nil])
  have he := (adj M).finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at he
  unfold size at h
  unfold linearSize
  omega

theorem realize_basis (i : Zed p q) (hd : 0 < d) :
    ∃ x : XY p d q → K, prodVal x = basisV K i := by
  let k : Fin d := ⟨0,hd⟩
  let x := Sum.elim (basisV K (i.1,k)) (basisV K (k,i.2))
  refine ⟨x,?_⟩
  funext j
  rw [prodVal,Finset.sum_eq_single k]
  · by_cases h : i.1=j.1 <;> simp [x,basisV,Prod.ext_iff,h]
  · intro a _ ha
    simp [x,basisV,Ne.symm ha]
  · simp

theorem prodVal_central (x a : XY p d q → K) (t : K) :
    prodVal (x+t • a) + prodVal (x+(-t) • a) =
      (prodVal x + prodVal x) + (2*t^2) • prodVal a := by
  funext i
  simp only [prodVal,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem small_step {F : Type} [RCLike F] {x : I → F} {P : (I → F) → Prop}
    (h : ∀ᶠ z in 𝓝 x, P z) (a : I → F) :
    ∃ t : F, t ≠ 0 ∧ P (x+t • a) ∧ P (x+(-t) • a) := by
  have he : Tendsto (fun t : F => x+t • a) (𝓝[≠] 0) (𝓝 x) := by
    have hc : Continuous (fun t : F => x+t • a) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  have hg : Tendsto (fun t : F => x+(-t) • a) (𝓝[≠] 0) (𝓝 x) := by
    have hc : Continuous (fun t : F => x+(-t) • a) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  exact ((show ∀ᶠ t in 𝓝[≠] (0:F), t ≠ 0 from self_mem_nhdsWithin).and ((he.eventually h).and (hg.eventually h))).exists

variable [RCLike F] (L : Lens F K)

theorem up_add (x y : I → F) : up L (x+y) = up L x + up L y := by ext; simp [up]
theorem up_smul (x : I → F) (t : F) : up L (t • x) = L.lift t • up L x := by ext; simp [up]
theorem up_basis (i : I) : up L (basisV F i) = basisV K i := by
  ext j; by_cases h : i=j <;> simp [up,basisV,h]

theorem up_prodVal (x : XY p d q → F) : up L (prodVal x) = prodVal (up L x) := by
  ext; simp [up,prodVal]

theorem graph_full [CharZero K] {x : XY p d q → F} {a : XY p d q → K} {b : Zed p q → K}
    {c : K} (hd : 0 < d)
    (h : ∀ᶠ z in 𝓝 x, dp (up L z) a + dp (up L (prodVal z)) b = c) :
    a = 0 ∧ b = 0 := by
  have h0 := h.self_of_nhds
  have hb : b=0 := by
    funext i
    obtain ⟨v,hv⟩ := realize_basis (K:=F) i hd
    obtain ⟨t,ht,hp,hn⟩ := small_step h v
    have he := prodVal_central x v t
    rw [hv] at he
    have hs := congrArg (fun z => dp (up L z) b) he
    simp only [up_add,up_smul,up_basis,dp_add,dp_scale,basis_dp] at hs
    rw [up_add,dp_add,up_smul,dp_scale] at hp
    rw [up_add,dp_add,up_smul,map_neg,dp_scale] at hn
    have hu : L.lift (2*t^2) * b i = 0 := by linear_combination hp + hn - hs - 2*h0
    exact (mul_eq_zero.mp hu).resolve_left ((map_ne_zero _).mpr (mul_ne_zero two_ne_zero (pow_ne_zero _ ht)))
  refine ⟨?_,hb⟩
  simp only [hb,dp_nil,add_zero] at h h0
  funext i
  obtain ⟨t,ht,hp,_⟩ := small_step h (basisV F i)
  rw [up_add,dp_add,up_smul,up_basis,dp_scale,basis_dp,h0] at hp
  exact (mul_eq_zero.mp (add_eq_left.mp hp)).resolve_left ((map_ne_zero _).mpr ht)

end MatrixComplexity.LimitedRandomness
