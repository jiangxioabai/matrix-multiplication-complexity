import MatrixComplexityLean.SeedMoveNear

/-! # A normalized conormal and all tests along straight lines through it -/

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

namespace Double

variable (L : MapV ℝ (XYZ p d q) I) (u : XY p d q → ℝ)
    (E : MapV ℝ (Fin 2) (Fin p)) (F : MapV ℝ (Fin 2) (Fin q))

local notation "M₁" => adj (window L)
local notation "P₁" => rowsP L u E
local notation "R₁" => colsR L u F
local notation "H₁" => lead L E F
local notation "δ₁" => moveBy L u E F

structure Origin (v : I → ℝ) : Prop where
  baseZero : pull L u v=0
  baseId : H₁ v = LinearMap.id
  indep : Indep P₁ R₁
  tight : ∀ᶠ x in 𝓝 u, Tight L x E F

variable {L : MapV ℝ (XYZ p d q) I} {u : XY p d q → ℝ}
    {E : MapV ℝ (Fin 2) (Fin p)} {F : MapV ℝ (Fin 2) (Fin q)}

variable {v : I → ℝ}

theorem origin_of (hp : pull L u v=0) (he : lead L E F v = LinearMap.id)
    (hr : ∀ᶠ x in 𝓝 u, linearSize (pull L x) ≤ linearSize (pull L u))
    (hb : linearSize (pull L u) ≤ 4*d) : Origin L u E F v := by
  have hm : adj (window L) v ∈ normals L u := ⟨v,hp,rfl⟩
  have hf := free_blocks hr hm (E:=E) (F:=F) he
  exact ⟨hp,he,hf,tight_near hf (hr.mono fun _ hx => hx.trans hb)⟩

theorem Origin.zeroL (o : Origin L u E F v) : rowsP L u E v = 0 := by simp [rowsP,o.baseZero]
theorem Origin.zeroR (o : Origin L u E F v) : colsR L u F v = 0 := by simp [colsR,o.baseZero]

theorem Origin.around (o : Origin L u E F v) (x) {D : (XY p d q → ℝ) → Prop}
    (h : ∀ᶠ y in 𝓝 u, D y) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      let w := v+t • x
      let y := u+moveBy L u E F w
      det (lead L E F w) ≠ 0 ∧ pull L y w=0 ∧ Tight L y E F ∧ D y := by
  have ht := move_near L u E F v x o.baseId o.baseZero
  filter_upwards [det_near L E F v x o.baseId,ht.eventually o.tight,ht.eventually h] with t he hg hh
  exact ⟨he,move_normal L u E F _ hg he,hg,hh⟩

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
