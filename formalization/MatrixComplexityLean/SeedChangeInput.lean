import MatrixComplexityLean.SeedTouches

/-! # Changing any one coordinate invalidates a generic correct input -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

variable [RCLike F] {R : Rules F} {U V : Set (I → F)} {P Q : Bank F I}
  {f g : Signal F I} {out : (I → F) → Bill}
variable {U V : Set (XYZ p d q → F)} {P : Bank F (XYZ p d q)}
    {out : (XYZ p d q → F) → Bill} {u : XY p d q → F}

def factors (x : XYZ p d q → F) := fun i => x (.inl i)
def claim (x : XYZ p d q → F) := fun i => x (.inr i)
def errorOf (x : XYZ p d q → F) := claim x - prodVal (factors x)
def Correct (x : XYZ p d q → F) := claim x = prodVal (factors x)

theorem correct_graph (x : XY p d q → F) : Correct (graphPoint x) := rfl

theorem correct_translate (x : XY p d q → F) (e : Zed p q → F) :
    Correct (translate x e) ↔ e=0 := by
  change prodVal x + e = prodVal x ↔ _
  exact add_eq_left

theorem as_error (x : XYZ p d q → F) :
    translate (factors x) (errorOf x) = x := by
  rw [translate,errorOf,add_sub_cancel]
  funext i; cases i <;> rfl

theorem changed (hp : 0 < p) (hq : 0 < q)
    (hu : ∀ i, u i ≠ 0) (i : XYZ p d q) :
    ¬Correct (graphPoint u + basisV F i) := by
  intro he
  rcases i with (⟨i,k⟩|⟨k,j⟩)|l
  · let j : Fin q := ⟨0,hq⟩
    have ht := congrFun he (i,j)
    simp [claim,factors,graphPoint,prodVal,basisV,add_mul,Finset.sum_add_distrib,
      ite_mul] at ht
    exact hu _ ht
  · let i : Fin p := ⟨0,hp⟩
    have ht := congrFun he (i,j)
    simp [claim,factors,graphPoint,prodVal,basisV,mul_add,Finset.sum_add_distrib,
      mul_ite] at ht
    exact hu _ ht
  have ht := congrFun he l
  simp [claim,factors,graphPoint,prodVal,basisV] at ht

variable [MeasureSpace F] [BorelSpace F] [IsLocallyFiniteMeasure (volume : Measure F)]
    [Measure.IsAddLeftInvariant (volume : Measure F)]

theorem generic_nonzero (I : Type) [Fintype I] :
    ∀ᵐ x : I → F, ∀ i, x i ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  filter_upwards [Stability.persistent (fun x : I → F => x i)] with x he hx
  have hz := he (analytic_proj i x).restrictScalars hx
  have ha : AnalyticOnNhd F (fun x : I → F => x i) univ := fun x _ => analytic_proj _ _
  have hb : AnalyticOnNhd F (fun _ : I → F => (0:F)) univ := fun _ _ => analyticAt_const
  have hh := ha.eqOn_of_preconnected_of_eventuallyEq hb isPreconnected_univ (mem_univ x)
    hz (mem_univ (fun _ => 1))
  exact one_ne_zero hh

end Machines

end MatrixComplexity.LimitedRandomness
