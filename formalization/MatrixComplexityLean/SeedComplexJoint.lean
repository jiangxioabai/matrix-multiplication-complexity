import MatrixComplexityLean.SeedComplexPrice

/-! # Complex output allocation without any reduced-area loss -/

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

namespace Holomorphic

variable {o : Alphabet ℂ}
variable {T : Type} [Fintype T] (S : Straight ℂ (XYZ p d q) T m)
    (B : MapV ℂ I (Zed p q)) (P : MapV ℂ T I)
    (u : XY p d q → ℂ)
local notation "ι" => RingHom.id ℂ

variable {u}

theorem codim_price (hardy : HardyCoordinates o) (ho : LocalOpen) (cut : Hyperplane)
    (h : ∀ᶠ x in 𝓝 u, Chart o S x ∧ fibre o S x 0 = 0)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) (ht : 0 < codim (fibre o S u)) :
    phi p d q (codim (fibre o S u)) ≤ 2*(m:ℝ) := by
  obtain ⟨n,hn,B,hB⟩ := cut_plane (fibre o S u)
  have hf : AnalyticAt ℂ (fun v => fibre o S u (B v)) 0 := by
    have he := fibre_analytic o S u h.self_of_nhds.1
    rw [← map_zero B] at he
    exact he.fun_comp (map_analytic B 0)
  obtain ⟨P,hP⟩ := square cut hf (by rw [map_zero,h.self_of_nhds.2]) hB
  have h1 : 0 < size (Fin n) := by simpa [size] using ht.trans_le hn
  have he := plane_price S B P hardy ho h hP hd h1
  simp only [size,Fintype.card_fin] at he
  exact (phi_mono (by exact_mod_cast hp) (by exact_mod_cast hd)
    (by exact_mod_cast hq) (by exact_mod_cast ht) (by exact_mod_cast hn)).trans he

/-- The complex part of Theorem 7.1 before ordering the accepting paths. -/
theorem joint_local (hardy : HardyCoordinates o) (ho : LocalOpen) (cut : Hyperplane)
    (inter : Intersection) (hp : 0 < p) (hd : 0 < d) (hq : 0 < q)
    {M N : A → ℕ} (R : (i : A) → Straight ℂ (XYZ p d q) (Fin (N i)) (M i))
    (h : ∀ᶠ x in 𝓝 u, ∀ i, Chart o (R i) x ∧
      (R i).res ι o (graphPoint x) = 0)
    (hi : ∀ᶠ e in 𝓝 (0 : Zed p q → ℂ), (∀ i, fibre o (R i) u e = 0) → e = 0) :
    ∃ a : A → ℕ, p*q ≤ ∑ i, a i ∧
      ∀ i, 0 < a i → phi p d q (a i) ≤ 2*(M i:ℝ) := by
  let f := fun i => fibre o (R i) u
  have hf (i : A) : ∀ᶠ x in 𝓝 u,
      Chart o (R i) x ∧ fibre o (R i) x 0 = 0 := by
    filter_upwards [h] with x hx
    simpa only [fibre,translate_zero] using hx i
  refine ⟨fun i => codim (f i),?_,fun i => codim_price _ hardy ho cut (hf i) hp hd hq⟩
  have h1 := inter f (fun i => fibre_analytic _ _ _ (h.self_of_nhds i).1)
    (fun i => (hf i).self_of_nhds.2)
  have h2 : single (fun x (j : Σ i, Fin (N i)) => f j.1 x j.2) :=
    hi.mono fun _ he hl => he fun i => funext fun j => congrFun hl ⟨i,j⟩
  rw [codim,(single_iff _).mp h2,Nat.sub_zero] at h1
  simpa [size,Zed] using h1

theorem joint (hardy : HardyCoordinates complexOps) (ho : LocalOpen) (cut : Hyperplane)
    (inter : Intersection) (hp : 0 < p) (hd : 0 < d) (hq : 0 < q)
    {M N : A → ℕ} (R : (i : A) → Straight ℂ (XYZ p d q) (Fin (N i)) (M i))
    (h : ∀ᶠ x in 𝓝 u, ∀ i, (R i).valid ι complexOps (graphPoint x) ∧
      (R i).res ι complexOps (graphPoint x) = 0)
    (hi : ∀ᶠ e in 𝓝 (0 : Zed p q → ℂ), (∀ i, fibre complexOps (R i) u e = 0) → e = 0) :
    ∃ a : A → ℕ, p*q ≤ ∑ i, a i ∧
      ∀ i, 0 < a i → phi p d q (a i) ≤ 2*(M i:ℝ) := by
  apply joint_local hardy ho cut inter hp hd hq R _ hi
  filter_upwards [h] with z hz
  exact fun i => ⟨chart_of_smooth _ _ _ complex_smooth (hz i).1,(hz i).2⟩

end Holomorphic

end MatrixComplexity.LimitedRandomness
