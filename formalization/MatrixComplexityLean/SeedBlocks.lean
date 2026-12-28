import MatrixComplexityLean.SeedDirectional
import MatrixComplexityLean.SeedCircuitPencil

/-! # Independent projections of the two input blocks -/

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

def together (X : Fin d → Fin p → ℝ) (Y : Fin d → Fin q → ℝ) : XY p d q → ℝ :=
  Sum.elim (fun i => X i.2 i.1) (fun j => Y j.1 j.2)

@[simp] theorem togetherL (X : Fin d → Fin p → ℝ) (Y : Fin d → Fin q → ℝ) (k) :
    pieceL k (together X Y) = X k := rfl
@[simp] theorem togetherR (X : Fin d → Fin p → ℝ) (Y : Fin d → Fin q → ℝ) (k) :
    pieceR k (together X Y) = Y k := rfl

variable (L : MapV ℝ (XYZ p d q) I) (u : XY p d q → ℝ)
    (E : MapV ℝ (Fin 2) (Fin p)) (F : MapV ℝ (Fin 2) (Fin q))

def projL : (XY p d q → ℝ) →ₗ[ℝ] (Fin d → V2) :=
  LinearMap.pi fun k => (adj E).comp (pieceL k)
def projR : (XY p d q → ℝ) →ₗ[ℝ] (Fin d → V2) :=
  LinearMap.pi fun k => (adj F).comp (pieceR k)
def pack : MapV ℝ (XY p d q) (XY 2 d 2) where
  toFun x := together (projL E x) (projR F x)
  map_add' x y := by simp only [map_add]; funext i; cases i <;> rfl
  map_smul' a x := by simp only [map_smul,RingHom.id_apply]; funext i; cases i <;> rfl

theorem pack_eq (x : XY p d q → ℝ) :
    pack E F x=0 ↔ projL E x=0 ∧ projR F x=0 := by
  constructor
  · intro h
    exact ⟨funext fun k => congrArg (pieceL k) h |>.trans (map_zero _),
      funext fun k => congrArg (pieceR k) h |>.trans (map_zero _)⟩
  intro h
  change together (projL E x) (projR F x) = _
  rw [h.1,h.2]
  funext i; cases i <;> rfl

def rowsP := (projL E).comp (pull L u)
def colsR := (projR F).comp (pull L u)
def compacted := (pack E F).comp (pull L u)

theorem compact_size (h : Indep (rowsP L u E) (colsR L u F)) :
    linearSize (compacted L u E F) = 4*d := by
  have he : Function.Surjective (compacted L u E F) := by
    intro x
    obtain ⟨w,hw,hy⟩ := h (fun k => pieceL k x) (fun k => pieceR k x)
    refine ⟨w,?_⟩
    change together (rowsP L u E w) (colsR L u F w) = _
    rw [hw,hy]
    funext i
    cases i <;> rfl
  rw [linearSize,LinearMap.range_eq_top.mpr he]
  simp [XY,Raw]
  ring

theorem compact_near (h : Indep (rowsP L u E) (colsR L u F)) :
    ∀ᶠ x in 𝓝 u, 4*d ≤ linearSize (compacted L x E F) := by
  have hc (w) : Continuous (fun x => compacted L x E F w) :=
    (pack E F).continuous_of_finiteDimensional.comp (pull_cont L w)
  obtain ⟨_,hg⟩ := chart hc u
  rw [← compact_size L u E F h]
  exact hg.mono fun _ h => h.1

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
