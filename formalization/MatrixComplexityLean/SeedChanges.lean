import MatrixComplexityLean.SeedSeparate

/-! # What a changing row or column direction forces -/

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

structure Study (L : MapV ℝ (XYZ p d q) I) (U : Set (XY p d q → ℝ))
    (u : XY p d q → ℝ) : Prop where
  stable : Stable L U
  one : oneOn L U
  pos : 0 < d
  mem : u ∈ U
  ne : normals L u ≠ ⊥
  bound : linearSize (pull L u) ≤ 3*d

namespace Study
variable (study : Study L U u)
include study
theorem extraL (ha : a ∈ perp (cols (normals L u))) (he : a ∉ perp (cols (total L U))) :
    3*d ≤ linearSize (pull L u) ∧ width (normals L u) = 2 ∧
      ∀ x ∈ LinearMap.range (pull L u), atL a x = 0 → x ∈ foot (normals L u) d := by
  obtain ⟨M,hm,i,j,h0⟩ := nonzero_matrix study.ne
  have h := excess study.pos (enough hm h0) (foot_le (study.stable.flat _ study.mem))
    (vanishL ha) (probeL study.stable study.one study.mem hm h0 he)
  exact ⟨h.1,h.2 study.bound⟩

theorem formsL (ha : a ∈ perp (cols (normals L u))) (he : a ∉ perp (cols (total L U))) :
    ∃ x : XY p d q → ℝ, ∃ t : ℝ, t ≠ 0 ∧ u+t • x ∈ U ∧
      ∃ M ∈ normals L (u+t • x), changeAt x M ∉ foot (normals L u) d := by
  by_contra! hn
  obtain ⟨M,hm,i,j,h0⟩ := nonzero_matrix study.ne
  let k : Fin d := ⟨0,study.pos⟩
  obtain ⟨z,hz⟩ := general_probeL study.stable study.one study.mem hm h0 he hn (basisV ℝ k)
  have hh : atL a z.val = 0 := vanishL ha z.property
  have ht : basisV ℝ k = 0 := hz.symm.trans hh
  simpa [basisV] using congrFun ht k

theorem extraR (ha : b ∈ perp (rows (normals L u))) (he : b ∉ perp (rows (total L U))) :
    3*d ≤ linearSize (pull L u) ∧ width (normals L u) = 2 ∧
      ∀ x ∈ LinearMap.range (pull L u), atR b x = 0 → x ∈ foot (normals L u) d := by
  obtain ⟨M,hm,i,j,h0⟩ := nonzero_matrix study.ne
  have h := excess study.pos (enough hm h0) (foot_le (study.stable.flat _ study.mem))
    (vanishR ha) (probeR study.stable study.one study.mem hm h0 he)
  exact ⟨h.1,h.2 study.bound⟩

theorem formsR (ha : b ∈ perp (rows (normals L u))) (he : b ∉ perp (rows (total L U))) :
    ∃ x : XY p d q → ℝ, ∃ t : ℝ, t ≠ 0 ∧ u+t • x ∈ U ∧
      ∃ M ∈ normals L (u+t • x), changeAt x M ∉ foot (normals L u) d := by
  by_contra! hn
  obtain ⟨M,hm,i,j,h0⟩ := nonzero_matrix study.ne
  let k : Fin d := ⟨0,study.pos⟩
  obtain ⟨z,hz⟩ := general_probeR study.stable study.one study.mem hm h0 he hn (basisV ℝ k)
  have hh : atR b z.val = 0 := vanishR ha z.property
  have ht : basisV ℝ k = 0 := hz.symm.trans hh
  simpa [basisV] using congrFun ht k

end Study
end Geometry

end MatrixComplexity.LimitedRandomness
