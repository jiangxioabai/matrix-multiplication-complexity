import MatrixComplexityLean.SeedPriceFreedom
import MatrixComplexityLean.SeedPriceLarge

/-! # One-coordinate changes give incorrect inputs and expose large components -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Accounting
open Deck Geometry
variable {u : XY p d q → ℝ} {b : Bill} {U : Set (XYZ p d q → ℝ)}
  {out : (XYZ p d q → ℝ) → Bill}
local notation "ι" => RingHom.id ℝ

def stepSize (n : ℕ) := ((n:ℝ)+1)⁻¹
def tweak (u : XY p d q → ℝ) (i : XYZ p d q) (n : ℕ) :=
  graphPoint u + stepSize n • basisV ℝ i

theorem near (u : XY p d q → ℝ) (i : XYZ p d q) :
    Tendsto (tweak u i) atTop (𝓝 (graphPoint u)) := by
  have h : Tendsto stepSize atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n => by
      change (n:ℝ) ≤ n+1; linarith) tendsto_natCast_atTop_atTop)
  simpa [tweak] using! (tendsto_const_nhds (x:=graphPoint u)).add
    (h.smul (tendsto_const_nhds (x:=basisV ℝ i)))

theorem incorrect (hp : 0 < p) (hq : 0 < q) (hu : ∀ i, u i ≠ 0) (i : XYZ p d q) (n : ℕ) :
    ¬ Correct (tweak u i n) := by
  have ht : stepSize n ≠ 0 := by unfold stepSize; positivity
  intro he
  rcases i with (⟨i,k⟩|⟨k,j⟩)|l
  · let j : Fin q := ⟨0,hq⟩
    have hv := congrFun he (i,j)
    simp [tweak,claim,factors,graphPoint,prodVal,basisV,add_mul,Finset.sum_add_distrib,
      ite_mul,ht,hu] at hv
  · let i : Fin p := ⟨0,hp⟩
    have hv := congrFun he (i,j)
    simp [tweak,claim,factors,graphPoint,prodVal,basisV,mul_add,Finset.sum_add_distrib,
      mul_ite,ht,hu] at hv
  have hv := congrFun he l
  simp [tweak,claim,factors,graphPoint,prodVal,basisV,ht] at hv

theorem unaffected {C : Finset (Finset (XYZ p d q))}
    (hu : free u) (hh : localRule U C) (hU : ∀ᶠ x in 𝓝 u, graphPoint x ∈ U)
    (i : XYZ p d q) (hi : i ∉ covered d C) :
    ∀ᶠ n in atTop, tweak u i n ∈ U := by
  have hs (s) (h : s ∈ C) : ∀ᶠ n in atTop, ∃ z ∈ U, ∀ j ∈ s, z j = tweak u i n j := by
    by_cases he : i ∈ s
    · exact (near u i).eventually (hu s (small hi h he) U hU)
    refine Eventually.of_forall fun _ => ⟨_,hU.self_of_nhds,?_⟩
    intro j hj
    simp [tweak,basisV,show i ≠ j from fun h => he (h ▸ hj)]
  filter_upwards [eventually_all_finset C |>.mpr hs] with n hn
  exact hh _ hn

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
