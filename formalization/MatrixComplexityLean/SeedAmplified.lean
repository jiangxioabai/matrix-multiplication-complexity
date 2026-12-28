import MatrixComplexityLean.SeedNormalImage
import MatrixComplexityLean.SeedVariation

/-! # A rank estimate for a diverging middle factor -/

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

variable {L : Lens ℝ K}

def Approaches (L : Lens ℝ K) (T : MapV K I J) (P : MapV ℝ I J) :=
  ∀ {x : I → K} {a : I → ℝ}, (∀ i, L.Near (x i) (a i)) → ∀ j, L.Near (T x j) (P a j)

variable {T : MapV K I J} {P : MapV ℝ I J}

omit [Fintype I] in
theorem Approaches.dual (h : Approaches L T P) : Approaches L (adj T) (adj P) := by
  intro x y hy i
  exact near_dp (x:=T (basisV K i)) (a:=P (basisV ℝ i))
    (h (fun j => by simpa [basisV,apply_ite L.lift] using L.near_lift (basisV ℝ i j))) hy

def Expands (L : Lens ℝ K) (G : MapV K J J) := ∀ v, TameVec L (G v) → Tiny L v

theorem lower_rank (h : Approaches L T P) {G} (hg : Expands L G) :
    linearSize P ≤ L.count (G.comp T) := by
  have hs : L.safe (G.comp T) ≤ LinearMap.ker P := by
    rintro a ⟨x,hx,he⟩
    exact LinearMap.mem_ker.mpr (funext fun j => (h hx j).unique (hg _ he j))
  have hh := Submodule.finrank_mono hs
  have hp := P.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hp
  have hr := L.rank_sum (G.comp T)
  unfold size at hr
  unfold linearSize
  omega

theorem rank_price (h : Approaches L T P) (G : MapV K J J) :
    linearSize P + L.count (G.comp T) ≤ size J + L.count ((adj T).comp (G.comp T)) := by
  let D := L.detected (G.comp T)
  let R := (adj P).comp D.subtype
  have he : LinearMap.range R ≤ L.detected ((adj T).comp (G.comp T)) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨z,hz,he⟩ := x.property
    exact ⟨z,hz,h.dual he⟩
  have hf : (LinearMap.ker R).map D.subtype ≤ LinearMap.ker (adj P) := by
    rintro _ ⟨x,hx,rfl⟩; exact hx
  have hb := Submodule.finrank_mono hf
  rw [← (Submodule.equivMapOfInjective D.subtype D.injective_subtype _).finrank_eq] at hb
  have hh := Submodule.finrank_mono he
  have hm := R.finrank_range_add_finrank_ker
  have ha := (adj P).finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at ha
  rw [← rank_adj P]
  unfold linearSize count size
  have hs := add_le_add hh hb
  rw [hm] at hs
  change Module.finrank ℝ (L.detected (G.comp T)) ≤ _ at hs
  omega

theorem amplified (h : Approaches L T P) {G} (hg : Expands L G) :
    2*linearSize P ≤ size J + L.count ((adj T).comp (G.comp T)) := by
  have := lower_rank h hg
  have := rank_price h G
  omega

end Singular

end MatrixComplexity.LimitedRandomness
