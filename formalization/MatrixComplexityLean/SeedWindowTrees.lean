import MatrixComplexityLean.SeedWindowValues

/-! # Matched real decision and complex polynomial equations for one seed -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Continuation
open Construction
open Holomorphic Deck
local notation "ι" => RingHom.id ℂ
variable [Fintype A] {D : Deck A ℝ p d q} {u : XY p d q → ℝ} {c : ℝ}
variable (L : Split p a r) (M : Split q b s)
variable (N : Nodes A) (i : A)

theorem prep [RCLike F] {R : Rules F} (h : Fast R r d s m m) :
    Can R (start F (XYZ p d q)) m (encWork (a*r) d (b*s) (bits (size A))+m)
      (testBank (fun x => shrink L M x N i)) :=
  Can.compute _ (encode_cost L M d (fun _ => N.lt _ _) (fun _ => N.lt _ _)) h

theorem real_tree (h : Fast (realRules false) r d s m m) :
    ∃ out, Computes (realRules false) out ∧
      ∀ x : XYZ p d q → ℝ, ((out x).accept=true ↔ Correct (shrink L M x N i)) ∧
        (out x).gates=m ∧ (out x).work ≤ encWork (a*r) d (b*s) (bits (size A))+m+r*s+m := by
  obtain ⟨out,hout,hc⟩ := counted _ _ (prep L M N i h)
  refine ⟨out,hout,fun x => ⟨(hc x).1.trans funext_iff.symm,(hc x).2.1,?_⟩⟩
  apply (hc x).2.2.trans
  simp [size,Zed]
  omega

theorem polynomial (h : Fast (equality window) r d s m m) :
    ∃ t ≤ m, ∃ S : Straight ℂ (XYZ p d q) (Fin (size (Zed r s))) t,
      (∀ x, Chart window S x) ∧ ∀ x, S.res ι window x=0 ↔ Correct (shrink L M x N i) := by
  obtain ⟨t,ht,S,hv,he⟩ := equations _ _ (prep L M N i h)
  let e := Fintype.equivFin (Zed r s)
  have hh (x) (j) : S.res ι window x j = errorOf (shrink L M x N i) (e.symm j) := he _ _
  refine ⟨t,ht,S,fun u => ⟨Eventually.of_forall hv,?_⟩,fun x => ?_⟩
  · apply analyticAt_pi_iff.mpr
    intro j
    simp_rw [hh]
    exact entire L M _ _ _ _
  rw [error_zero]
  constructor
  · intro ha
    funext j
    have hj := hh x (e j)
    rw [ha,e.symm_apply_apply] at hj
    exact hj.symm
  intro ha
  funext j
  rw [hh,ha]
  rfl

end Continuation

end Machines

end MatrixComplexity.LimitedRandomness
