import MatrixComplexityLean.SeedMultiplier
import MatrixComplexityLean.SeedNearArguments

/-! # Selecting the gates with unbounded scaled reverse multipliers -/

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

namespace Singular

open Geometry

variable {T : Type} [Fintype T] (L : Lens ℝ K)
    (E : Implicit K (XYZ p d q) X (Fin m) T) (u : XY p d q → K)
    (c : T → K)
local notation "β₀" => base (jacobian u)

def active := Finset.univ.filter (fun i => ¬L.Limited (multipliers E c i))

theorem active_iff (i : Fin m) : i ∈ active L E c ↔ ¬L.Limited (multipliers E c i) := by
  simp [active]

theorem inactive_bound {i : Fin m} (hi : i ∉ active L E c) : L.Limited (multipliers E c i) := by
  simpa [active] using hi

def middle (A : Finset (Fin m)) :=
  exchange (fun i : A => E.coeff i * multipliers E c i)

theorem active_cost (he : ∀ i, ∃ a ≠ 0, L.Near (E.coeff i) a) :
    Expands L (middle E c (active L E c)) := by
  apply expensive
  intro i hi
  obtain ⟨a,ha,hg⟩ := he i
  have hn : E.coeff i ≠ 0 := fun hz => ha (hg.unique (hz.symm ▸ L.small_zero))
  apply (active_iff L E c i).mp i.property
  simpa only [inv_mul_cancel_left₀ hn] using (hg.inv ha).limited.mul hi

def quad (A : Finset (Fin m)) : MapV K (XY p d q) (XY p d q) :=
  let P := arguments E β₀ A
  (adj P).comp ((middle E c A).comp P)

theorem gate_sum (A : Finset (Fin m)) (x y : XY p d q → K) :
    dp y (quad E u c A x) =
      ∑ i ∈ A, E.secondLift (β₀ x) (β₀ y) i * multipliers E c i := by
  rw [quad,LinearMap.comp_apply,← adj_spec]
  rw [dp,Fintype.sum_sum_type,← Finset.sum_add_distrib,← Finset.sum_attach A]
  refine Finset.sum_congr rfl fun i _ => ?_
  let X := E.U (β₀ x)
  let Y := E.U (β₀ y)
  change E.L Y i * (E.coeff i * multipliers E c i * E.B X i) +
    E.B Y i * (E.coeff i * multipliers E c i * E.L X i) =
      E.coeff i * (E.L X i * E.B Y i + E.B X i * E.L Y i) * multipliers E c i
  ring

end Singular

end MatrixComplexity.LimitedRandomness
