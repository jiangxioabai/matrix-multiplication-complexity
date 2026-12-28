import MatrixComplexityLean.SeedSection

/-! # Exact rank charge for deleting a fresh inner index -/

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


theorem removal (hk : k ∉ S)
    (hr : ∀ v ∈ U, ∀ᶠ x in 𝓝 v, linearSize (pull L x) ≤ linearSize (pull L v)) :
    linearSize (cut L (insert k S) u) + width (sectionSpace L U S u) ≤
      linearSize (cut L S u) := by
  let W := sectionSpace L U S u
  let R := LinearMap.range (cut L S u)
  let D := (mask (insert k S)).comp R.subtype
  have h1 : LinearMap.range (cut L (insert k S) u) ≤ LinearMap.range D := by
    rintro _ ⟨x,rfl⟩
    refine ⟨⟨cut L S u x,⟨x,rfl⟩⟩,?_⟩
    exact mask_mask (Finset.subset_insert k S) (pull L u x)
  let f : (cols W × rows W) →ₗ[ℝ] LinearMap.ker D := {
    toFun := fun y => ⟨⟨pane k (y.1.val,y.2.val),sec_pane hk hr y.1 y.2⟩,
      mask_kill (Finset.mem_insert_self k S) _⟩
    map_add' := fun x y => Subtype.ext (Subtype.ext (map_add (pane k)
      (x.1.val,x.2.val) (y.1.val,y.2.val)))
    map_smul' := fun t x => Subtype.ext (Subtype.ext (map_smul (pane k) t
      (x.1.val,x.2.val))) }
  have hi : Function.Injective f := by
    intro x y he
    have hp : (x.1.val,x.2.val) = (y.1.val,y.2.val) :=
      pane_injective k (congrArg (fun z : LinearMap.ker D => z.val.val) he)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))
  have h2 := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_prod] at h2
  exact (Nat.add_le_add (Submodule.finrank_mono h1) h2).trans_eq D.finrank_range_add_finrank_ker

end Geometry

end MatrixComplexity.LimitedRandomness
