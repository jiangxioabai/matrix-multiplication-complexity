import MatrixComplexityLean.SeedThinDuo

/-! # A finite-size solver under explicit capacity and rank conditions -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Thin
open Construction
open DeltaRule.RectangularRankPowerProgram
variable (T : Book k) (B : Book l) (R : Book r)
    (E : Layout n k p) (F : Layout p l s) (L : Layout p a u) (M : Layout d b v)
    (C : RectangularDecomposition a b a r)
variable [Fintype A] [Nonempty A]
theorem finite (E : Layout n k p) (F : Layout p l s) (L : Layout p a u) (M : Layout d b v)
    {ρ : Rules ℝ} {K m₀ m₁ m₂ : ℕ} {p' d' q' : ℕ}
    (hp : p' ≤ n) (hd : d' ≤ d) (hq : q' ≤ n)
    (hn : T.capacity 2 ^2 * B.capacity 2 ^2 ≤ Deck.threshold (size A) ε)
    (hi : T.capacity 2 ^2 * R.capacity 3 ≤ Deck.threshold (size A) ε)
    (hC : Few C K) (hg : Fast ρ d s d m₀ m₀)
    (hm : Fast ρ u v u m₁ m₁) (hh : Fast ρ v u (a*d) m₂ m₂) :
    let j := bits (size A)
    System ρ A p' d' q' (gates a d s u v K m₀ m₁ m₂)
      (count T B R j j j p d a b s u v K m₀ m₁ m₂) ε := by
  let P : Fin p' ↪ Fin n := Fin.castLEEmb hp
  let D : Fin d' ↪ Fin d := Fin.castLEEmb hd
  let Q : Fin q' ↪ Fin n := Fin.castLEEmb hq
  obtain ⟨N⟩ := has_nodes A
  let t := sample N (normBox T B)
  let w := sample N (innerBox T R)
  let Z := fill P D Q
  refine ⟨fun i x => test₁ T B E F (Z x) (t i),
    fun i x => test₂ T R E L M C (Z x) (w i),?_,?_,?_⟩
  · intro i
    have he := tests_quadratic P D Q T B R E F L M C (t i) (w i)
    exact ⟨he.1,he.2,both_cost T B R E F L M C Can.initial Z (present _ _ _)
      (sample_short N _ i) (sample_short N _ i) hC hg hm hh⟩
  · intro x hx i
    have he := tests_correct T B R E F L M C (Z x) ((fill_iff P D Q x).mpr hx)
    exact ⟨he.1 _,he.2 _⟩
  intro x s hs ht
  apply (fill_iff P D Q x).mp
  apply recover T B R E F L M C
  · exact decoded N (test₁_degree T B E F (Z x)) ((volume_norm _ _).le.trans (hn.trans hs))
      fun i hi => (ht i hi).1
  exact decoded N (test₂_degree T R E L M C (Z x)) ((volume_inner _ _).le.trans (hi.trans hs))
    fun i hi => (ht i hi).2

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
