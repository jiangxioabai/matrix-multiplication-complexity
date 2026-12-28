import MatrixComplexityLean.SeedWindowTrees
import MatrixComplexityLean.SeedFastProduct

/-! # A perfectly complete family satisfying the complex isolation hypothesis -/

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
theorem combined [Nonempty A] (L : Split p a r) (M : Split q b s) (N : Nodes A) (hε : 0 ≤ ε) (hs : a*b ≤ threshold (size A) ε)
    (h : Provides r d s m) :
    ∃ D : Deck A ℝ p d q, Isolated D (threshold (size A) ε) ∧
      Valid (realRules false) D (uniform _) 1 ε ∧ Budget D m ∧
      ∀ i x, (D i x).work ≤ encWork (a*r) d (b*s) (bits (size A))+m+r*s+m := by
  choose D hc hd using fun i => real_tree L M N i (fast_provided _ h)
  choose t ht H hH hz using fun i => polynomial L M N i (fast_provided _ h)
  refine ⟨D,?_,⟨hc,?_,?_⟩,fun i x => (hd i x).2.1.le,fun i x => (hd i x).2.2⟩
  · apply Eventually.of_forall
    intro u T _ hT
    refine ⟨fun i => t i,fun _ => size (Zed r s),fun i => H i,?_,?_,?_,?_⟩
    · intro i
      rw [gates,(hd i _).2.1]
      exact ht i
    · intro i
      exact Eventually.of_forall fun x he =>
        (hd i x).1.mpr ((lifted L M _ _ _).mp ((hz i _).mp he))
    · exact Eventually.of_forall fun x i => ⟨hH i x,(hz i _).mpr
        (correct_encoded L M _ _ _ (correct_graph x))⟩
    exact Eventually.of_forall fun e he => (correct_translate _ _).mp
      (correct_recovered L M _ N (hs.trans hT.ge) fun i hi =>
        (hz i _).mp (he ⟨i,hi⟩))
  · intro x hx
    rw [← (uniform A).all]
    exact Law.mono _ fun i _ => (Deck.mem _ _).mpr
      ((hd i x).1.mpr (correct_encoded L M _ _ _ hx))
  intro x hx
  by_contra! hbad
  exact hx (correct_recovered L M x N (hs.trans ((Deck.cut hε _).mp hbad))
    fun i hi => (hd i x).1.mp ((Deck.mem _ _).mp hi))

end Continuation

end Machines

end MatrixComplexity.LimitedRandomness
