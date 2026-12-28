import MatrixComplexityLean.SeedFibreCost
import MatrixComplexityLean.SeedFastProduct

/-! # The outer encoding maps output errors linearly -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Construction
variable [RCLike F] {R : Rules F} {P Q B C : Bank F I} {f g : Signal F I}
  {out : (I → F) → Bill} {u₁ u₂ v₁ v₂ : ℕ}


variable (L : Split p a r) (M : Split q b s) (h : Fin a → ℕ) (g : Fin b → ℕ)

def readCell (i : Option (Fin p)) (j : Option (Fin q)) : (Zed p q → F) →ₗ[F] F where
  toFun x := readTwo x Prod.mk i j
  map_add' := by intro x y; cases i <;> cases j <;> simp [readTwo]
  map_smul' := by intro x y; cases i <;> cases j <;> simp [readTwo]

def compress : MapV F (Zed p q) (Zed r s) :=
  LinearMap.pi fun i => ∑ z : Fin a × Fin b, ((h z.1:F)*(g z.2:F)) •
    readCell (L.pick z.1 i.1) (M.pick z.2 i.2)

theorem linear_error (x : XYZ p d q → F) :
    errorOf (encode L M x h g) = compress L M h g (errorOf x) := by
  ext ⟨i,j⟩
  rw [error_formula]
  simp only [error_read,compress,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul]
  rfl

theorem offset (x : XY p d q → F) (e : Zed p q → F) : errorOf (translate x e) = e := by
  change prodVal x + e - prodVal x = e
  abel

variable [Fintype A] (N : Nodes (A × Fin k))

def passSpace (i : A) : Slice.Subspace (Zed p q) :=
  ⨅ j : Fin k, LinearMap.ker (compress L M (N.left (i,j)) (N.right a (i,j)))

theorem pass_iff (i : A) (x : XY p d q → ℝ) (e : Zed p q → ℝ) :
    passes L M N i (translate x e) ↔ e ∈ passSpace L M N i := by
  simp only [passes,shrink,error_zero,linear_error,offset,passSpace,Submodule.mem_iInf,
    LinearMap.mem_ker]

open Deck
theorem passes_affine {D : Deck A ℝ p d q} {R : Rules ℝ} {ε : ℝ} {w : Law A}
    (hr : R.ops = realOps) (hv : Valid R D w 1 ε)
    (he : ∀ i x, (D i x).accept = true ↔ passes L M N i x) : Deck.Affine R D := by
  have hs : Smooth R.ops := hr.symm ▸ real_smooth
  filter_upwards [hv.generic hs] with u hu
  intro i hi
  obtain ⟨V,hv,hg,hh⟩ := hu i
  refine ⟨V,⟨hv,hg,hh⟩,Eventually.of_forall fun z =>
    ⟨passSpace L M N i,Eventually.of_forall fun e => ?_⟩⟩
  rw [Deck.mem,he,pass_iff]
  refine ⟨fun h => (pass_iff L M N i z e).mp ((he _ _).mp ?_),id⟩
  rw [hh _ h]
  exact (Deck.mem _ _).mp hi

end Construction

end Machines

end MatrixComplexity.LimitedRandomness
