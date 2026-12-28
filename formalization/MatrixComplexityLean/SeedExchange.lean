import MatrixComplexityLean.SeedNestedBox

/-! # A block exchange argument for support growth -/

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


theorem Box.extend_eq {F : (XY p d q → ℝ) → Z} (c : Box V)
    (h : ∀ k, ∀ x ∈ V, ∀ y ∈ V, same {k} x y → F x = F y)
    (hu : u ∈ V) (hv : v ∈ V) : F u = F v := by
  suffices ∀ T, same T u v → F u = F v from this Finset.univ (by simp [same])
  intro T
  induction T using Finset.induction_on generalizing u with
  | empty =>
    intro he
    exact congrArg F (funext fun i => he i (Finset.notMem_empty _))
  | @insert k S hk ih =>
    intro he
    let z := fun i => if block i=k then v i else u i
    have hz : z ∈ V := c _ hu _ hv z (fun i => by unfold z; split <;> simp)
    refine (h k u hu z hz (fun i hi => by simp [z,mt Finset.mem_singleton.mpr hi])).trans
      (ih hz ?_)
    intro i hi
    by_cases h' : block i=k
    · simp [z,h']
    · exact (if_neg h').trans (he i (by simp [h',hi]))

def total (L : MapV ℝ (XYZ p d q) I) (V : Set (XY p d q → ℝ)) :=
  ⨆ v : V, normals L v.val

theorem normal_total (hv : v ∈ V) : normals L v ≤ total L V :=
  le_iSup (fun w : V => normals L w.val) ⟨v,hv⟩

theorem Nested.stagnant (c : Nested L U V) (hu : u ∈ V)
    (h : ∀ k, k ∉ S → width (sectionSpace L U (insert k S) u) ≤ width (sectionSpace L U S u)) :
    width (total L V) ≤ width (sectionSpace L U S u) := by
  let T := fun x => sectionSpace L U S x
  let F := fun x => (cols (T x),rows (T x))
  have hc (k : Fin d) (x) (hx : x ∈ V) :
      F x = (cols (sectionSpace L U (insert k S) x),rows (sectionSpace L U (insert k S) x)) := by
    have hs : T x ≤ sectionSpace L U (insert k S) x := sec_mono (Finset.subset_insert _ _)
    have hw : width (sectionSpace L U (insert k S) x) ≤ width (T x) := by
      by_cases hk : k ∈ S
      · rw [Finset.insert_eq_of_mem hk]
      · exact (c.widths _ _ hx _ hu).le.trans ((h _ hk).trans (c.widths _ _ hu _ hx).le)
    exact Prod.ext (width_eq hs hw).1 (width_eq hs hw).2
  have hs (x) (hx : x ∈ V) : F x = F u := by
    refine c.box.extend_eq (fun k y hy z hz he => ?_) hx hu
    have ht := sec_eq (U:=U) (L:=L) (he.mono (Finset.singleton_subset_iff.mpr
      (Finset.mem_insert_self k S)))
    rw [hc k y hy,hc k z hz,ht]
  have h1 : cols (total L V) ≤ cols (T u) := by
    apply cols_le
    intro M hM j
    have ht : total L V ≤ (cols (T u)).comap (col j) := by
      refine iSup_le fun v a ha => ?_
      have e : cols (T v.val) = cols (T u) := congrArg Prod.fst (hs _ v.property)
      rw [← e]
      exact col_mem (sec_mem (c.inside v.property) (fun _ _ => rfl) ha) j
    exact ht hM
  have h2 : rows (total L V) ≤ rows (T u) := by
    apply rows_le
    intro M hM i
    have ht : total L V ≤ (rows (T u)).comap (row i) := by
      refine iSup_le fun v a ha => ?_
      have e : rows (T v.val) = rows (T u) := congrArg Prod.snd (hs _ v.property)
      rw [← e]
      exact row_mem (sec_mem (c.inside v.property) (fun _ _ => rfl) ha) i
    exact ht hM
  exact Nat.add_le_add (Submodule.finrank_mono h1) (Submodule.finrank_mono h2)

end Geometry

end MatrixComplexity.LimitedRandomness
