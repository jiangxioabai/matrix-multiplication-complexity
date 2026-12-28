import MatrixComplexityLean.SeedMinor

/-! # Active probes cover the full inner space -/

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
variable {U : Set (XY p d q → ℝ)}
variable {W H : SpaceV (Zed p q)} {S T : Finset (Fin d)} {k : Fin d}
  {u v : XY p d q → ℝ} {L : MapV ℝ (XYZ p d q) I}
variable {V : Set (XY p d q → ℝ)}
variable {M : Zed p q → ℝ} {i : Fin p} {j : Fin q}
    {a : Fin p → ℝ} {b : Fin q → ℝ}

theorem spanL (ha : a ∉ perp (cols W)) : ∃ j, ¬ W ≤ killsL a j := by
  by_contra! h
  apply ha
  have ht : cols W ≤ LinearMap.ker (dotDual a) :=
    cols_le fun x hx j => h j hx
  exact fun x hx => ht hx

theorem general_probeL (st : Stable L U) (ho : oneOn L U)
    (hu : u ∈ U) (hm : M ∈ normals L u) (h0 : M (i,j) ≠ 0)
    (ha : a ∉ perp (cols (total L U)))
    {D : SpaceV (XY p d q)}
    (hr : ∀ v t, t ≠ (0:ℝ) → u+t • v ∈ U → ∀ N ∈ normals L (u+t • v), changeAt v N ∈ D) :
    Function.Surjective ((atL a).comp D.subtype) := by
  obtain ⟨s,hs⟩ := spanL ha
  let E := D.map (atL a)
  let f := fun z : (XY p d q → ℝ) × (Zed p q → ℝ) => atR (row i z.2) z.1
  have hf : Continuous f := by
    apply continuous_pi
    intro k
    simp only [f,atR_eval]
    change Continuous (fun z : (XY p d q → ℝ) × (Zed p q → ℝ) =>
      ∑ l, z.2 (i,l) * z.1 (.inr (k,l)))
    fun_prop
  intro y
  obtain ⟨x,hx,_⟩ := anyPair h0 y (0 : Fin d → ℝ)
  have ht : f (x,M) ∈ E := by
    refine st.limit_closed hs (E.closed_of_finiteDimensional.preimage hf)
      ?_ hu hm x
    intro v t ht hv N hn he
    have h₁ : atL a (changeAt v N) ∈ E := ⟨_,hr _ _ ht hv N hn,rfl⟩
    have hg := E.smul_mem (N (i,s)) h₁
    rw [(ho _ hv _ hn).left a v i s] at hg
    have he' : dp a (col s N) ≠ 0 := he
    have h' := E.smul_mem (dp a (col s N))⁻¹ hg
    rw [inv_smul_smul₀ he'] at h'
    exact h'
  change atR (row i M) x ∈ E at ht
  rw [hx] at ht
  obtain ⟨v,hv,h⟩ := ht
  exact ⟨⟨v,hv⟩,h⟩

theorem probeL (st : Stable L U) (ho : oneOn L U)
    (hu : u ∈ U) (hm : M ∈ normals L u) (h0 : M (i,j) ≠ 0)
    (ha : a ∉ perp (cols (total L U))) :
    Function.Surjective ((atL a).comp (LinearMap.range (pull L u)).subtype) :=
  general_probeL st ho hu hm h0 ha (fun _ _ ht _ _ hn => displaced ht hn)

theorem spanR (ha : b ∉ perp (rows W)) : ∃ i, ¬ W ≤ killsR b i := by
  by_contra! h
  apply ha
  have ht : rows W ≤ LinearMap.ker (dotDual b) :=
    rows_le fun x hx i => h i hx
  exact fun x hx => ht hx

theorem general_probeR (st : Stable L U) (ho : oneOn L U)
    (hu : u ∈ U) (hm : M ∈ normals L u) (h0 : M (i,j) ≠ 0)
    (ha : b ∉ perp (rows (total L U)))
    {D : SpaceV (XY p d q)}
    (hr : ∀ v t, t ≠ (0:ℝ) → u+t • v ∈ U → ∀ N ∈ normals L (u+t • v), changeAt v N ∈ D) :
    Function.Surjective ((atR b).comp D.subtype) := by
  obtain ⟨s,hs⟩ := spanR ha
  let E := D.map (atR b)
  let f := fun z : (XY p d q → ℝ) × (Zed p q → ℝ) => atL (col j z.2) z.1
  have hf : Continuous f := by
    apply continuous_pi
    intro k
    simp only [f,atR_eval]
    change Continuous (fun z : (XY p d q → ℝ) × (Zed p q → ℝ) =>
      ∑ l, z.2 (l,j) * z.1 (.inl (l,k)))
    fun_prop
  intro y
  obtain ⟨x,_,hx⟩ := anyPair h0 (0 : Fin d → ℝ) y
  have ht : f (x,M) ∈ E := by
    refine st.limit_closed hs (E.closed_of_finiteDimensional.preimage hf)
      ?_ hu hm x
    intro v t ht hv N hn he
    have h₁ : atR b (changeAt v N) ∈ E := ⟨_,hr _ _ ht hv N hn,rfl⟩
    have hg := E.smul_mem (N (s,j)) h₁
    rw [(ho _ hv _ hn).right b v s j] at hg
    have he' : dp b (row s N) ≠ 0 := he
    have h' := E.smul_mem (dp b (row s N))⁻¹ hg
    rw [inv_smul_smul₀ he'] at h'
    exact h'
  change atL (col j M) x ∈ E at ht
  rw [hx] at ht
  obtain ⟨v,hv,h⟩ := ht
  exact ⟨⟨v,hv⟩,h⟩

theorem probeR (st : Stable L U) (ho : oneOn L U)
    (hu : u ∈ U) (hm : M ∈ normals L u) (h0 : M (i,j) ≠ 0)
    (ha : b ∉ perp (rows (total L U))) :
    Function.Surjective ((atR b).comp (LinearMap.range (pull L u)).subtype) :=
  general_probeR st ho hu hm h0 ha (fun _ _ ht _ _ hn => displaced ht hn)

end Geometry

end MatrixComplexity.LimitedRandomness
