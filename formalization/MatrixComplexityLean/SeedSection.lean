import MatrixComplexityLean.SeedMask

/-! # Variation in deleted blocks enlarges the remaining direction spaces -/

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

def sectionSpace (L : MapV ℝ (XYZ p d q) I) (U : Set (XY p d q → ℝ))
    (S : Finset (Fin d)) (u : XY p d q → ℝ) :=
  ⨆ v : {v // v ∈ U ∧ same S u v}, normals L v.val

variable {U : Set (XY p d q → ℝ)}
variable {W H : SpaceV (Zed p q)} {S T : Finset (Fin d)} {k : Fin d}
  {u v : XY p d q → ℝ} {L : MapV ℝ (XYZ p d q) I}

theorem sec_le (h : ∀ v ∈ U, same S u v → normals L v ≤ W) :
    sectionSpace L U S u ≤ W :=
  iSup_le fun v => h _ v.property.1 v.property.2

theorem sec_mem (hv : v ∈ U) (h : same S u v) :
    normals L v ≤ sectionSpace L U S u :=
  le_iSup (fun w : {w // w ∈ U ∧ same S u w} => normals L w.val) ⟨v,hv,h⟩

theorem sec_mono (h : S ⊆ T) : sectionSpace L U S u ≤ sectionSpace L U T u :=
  sec_le fun _ hv he => sec_mem hv (he.mono h)

theorem sec_eq (h : same S u v) : sectionSpace L U S u = sectionSpace L U S v := by
  apply le_antisymm
  · exact sec_le fun _ ha he => sec_mem ha fun i hi => (h i hi).symm.trans (he i hi)
  · exact sec_le fun _ ha he => sec_mem ha fun i hi => (h i hi).trans (he i hi)

theorem sec_pane (hk : k ∉ S)
    (hr : ∀ v ∈ U, ∀ᶠ x in 𝓝 v, linearSize (pull L x) ≤ linearSize (pull L v))
    (a : cols (sectionSpace L U S u)) (b : rows (sectionSpace L U S u)) :
    pane k (a.val,b.val) ∈ LinearMap.range (cut L S u) := by
  let R := LinearMap.range (cut L S u)
  have hp (v) (hv : v ∈ U) (hs : same S u v)
      (z : Zed p q → ℝ) (hz : z ∈ normals L v)
      (x : XY p d q → ℝ) (y) (hy : adj (jacobian x) z = pane k y) :
      pane k y ∈ R := by
    obtain ⟨c,hc⟩ := normal_image L v (hr _ hv) hz x
    unfold R
    rw [hs.cut_eq]
    exact ⟨c,by rw [cut,LinearMap.comp_apply,hc,hy,mask_pane hk]⟩
  let A : MapV ℝ (Fin p) (XY p d q) := (pane k).comp (LinearMap.inl _ _ _)
  let B : MapV ℝ (Fin q) (XY p d q) := (pane k).comp (LinearMap.inr _ _ _)
  have h1 : cols (sectionSpace L U S u) ≤ R.comap A := by
    apply cols_le
    intro M hM j
    have h : sectionSpace L U S u ≤ (R.comap A).comap (col j) :=
      sec_le fun v hv hs z hz => hp v hv hs z hz _ _ (left_hessian z k j)
    exact h hM
  have h2 : rows (sectionSpace L U S u) ≤ R.comap B := by
    apply rows_le
    intro M hM i
    have h : sectionSpace L U S u ≤ (R.comap B).comap (row i) :=
      sec_le fun v hv hs z hz => hp v hv hs z hz _ _ (right_hessian z k i)
    exact h hM
  have he : (a.val,b.val) = (a.val,0) + (0,b.val) := by simp
  rw [he,map_add]
  exact R.add_mem (h1 a.property) (h2 b.property)

end Geometry

end MatrixComplexity.LimitedRandomness
