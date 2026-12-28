import MatrixComplexityLean.SeedBoth

/-! # Two varying supports force a scalar inner dimension -/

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

namespace Study
variable (study : Study L U u)
include study

theorem split (hl : ¬cols (total L U) ≤ cols (normals L u))
    (hr : ¬rows (total L U) ≤ rows (normals L u)) : d = 1 := by
  obtain ⟨a,ha,ha'⟩ := separate hl
  obtain ⟨b,hb,hb'⟩ := separate hr
  obtain ⟨G,hG⟩ := study.factor ha ha' hb
  obtain ⟨M,hm,i,j,h0⟩ := nonzero_matrix study.ne
  have hs := study.active hm h0 ha'
  have ht : Function.Surjective G := by
    intro z
    obtain ⟨x,hx⟩ := probeR study.stable study.one study.mem hm h0 hb' z
    exact ⟨atL a x.val,(hG _ x.property).trans hx⟩
  by_contra he
  have hd := study.pos
  let k : Fin d := ⟨0,hd⟩
  let l : Fin d := ⟨1,by omega⟩
  let y := basisV ℝ k
  let z := basisV ℝ l
  obtain ⟨r,hr⟩ := ht y
  obtain ⟨x,hx,hz⟩ := anyPair h0 r z
  let f := fun s : (XY p d q → ℝ) × (Zed p q → ℝ) => G (atR (row i s.2) s.1)
  let g := fun s : (XY p d q → ℝ) × (Zed p q → ℝ) => atL (col j s.2) s.1
  have hf : Continuous f := by
    apply G.continuous_of_finiteDimensional.comp
      (f:=fun s : (XY p d q → ℝ) × (Zed p q → ℝ) => atR (row i s.2) s.1)
    apply continuous_pi
    intro k
    change Continuous (fun s : (XY p d q → ℝ) × (Zed p q → ℝ) =>
      ∑ a, s.2 (i,a) * s.1 (.inr (k,a)))
    fun_prop
  have hg : Continuous g := by
    apply continuous_pi
    intro k
    change Continuous (fun s : (XY p d q → ℝ) × (Zed p q → ℝ) =>
      ∑ a, s.2 (a,j) * s.1 (.inl (a,k)))
    fun_prop
  let B := {v | f v k * g v l = f v l * g v k}
  have hc : IsClosed B := isClosed_eq (by fun_prop) (by fun_prop)
  have he : (x,M) ∈ B :=
    study.stable.limit_closed hs hc (fun v _ ht hv N hn he =>
      (study.one _ hv _ hn).proportional (hG _ (displaced ht hn)) he i k l)
      study.mem hm x
  have hkl : k ≠ l := by simp [k,l,Fin.ext_iff]
  simpa [B,f,g,hx,hz,hr,y,z,basisV,hkl,Ne.symm hkl] using he

theorem dichotomy :
    width (total L U) ≤ 3 ∨
      (d = 1 ∧ linearSize (pull L u) = 3 ∧ width (normals L u) = 2) := by
  obtain ⟨N,hn,r,s,hn'⟩ := nonzero_matrix study.ne
  have hp := side_pos hn hn'
  have hn3 : width (normals L u) ≤ 3 := by
    have h1 := (normal_width (study.stable.flat _ study.mem)).trans study.bound
    rw [mul_comm 3] at h1
    exact Nat.le_of_mul_le_mul_left h1 study.pos
  by_cases hl : cols (total L U) ≤ cols (normals L u)
  · have ht := Submodule.finrank_mono hl
    by_cases hr : rows (total L U) ≤ rows (normals L u)
    · exact Or.inl ((Nat.add_le_add ht (Submodule.finrank_mono hr)).trans hn3)
    obtain ⟨_,he,h2⟩ := study.boundR hr
    left
    simp only [width,widthOf] at he h2 hp ⊢
    omega
  obtain ⟨h1,he,h2⟩ := study.boundL hl
  by_cases hr : rows (total L U) ≤ rows (normals L u)
  · have ht := Submodule.finrank_mono hr
    left
    simp only [width,widthOf] at he h2 hp ⊢
    omega
  have h := study.split hl hr
  exact Or.inr ⟨h,by simpa [h] using le_antisymm study.bound h1,he⟩

end Study
end Geometry

end MatrixComplexity.LimitedRandomness
