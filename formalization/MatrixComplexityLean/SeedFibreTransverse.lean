import MatrixComplexityLean.SeedFibreRational
import MatrixComplexityLean.SeedFibreIncidence

/-! # A rational isolated section of the predicted dimension -/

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

namespace Dimension
open Slice
local notation "ι" => RingHom.id ℝ
variable {f : (I → ℝ) → A → ℝ} {E : Set (I → ℝ)}

theorem component (B : J × I → ℝ) (j : J) (U : Set (I → ℝ)) (hu : U ∈ 𝓝 0)
    (hh : B ∉ front {x ∈ U | f x=0} (fun v => axis j v j) (chart j)) :
    ∀ᶠ x in 𝓝 (0 : J → ℝ), f (matrix (Function.curry B) ι x) = 0 → x j = 0 := by
  let E := {x ∈ U | f x=0}
  let T := {p | ∃ v, (v ∘ Sum.inl) ∈ E ∧ axis j v j ≠ 0 ∧ p = (axis j v j,chart j v)}
  have ho : (closure T)ᶜ ∈ 𝓝 ((0:ℝ),B) := isClosed_closure.isOpen_compl.mem_nhds hh
  have hp : Tendsto (fun x : J → ℝ => (x j,B)) (𝓝 0) (𝓝 ((0:ℝ),B)) :=
    ((continuous_apply j).prodMk continuous_const).tendsto 0
  have ht := (matrix (Function.curry B) ι).continuous_of_finiteDimensional.tendsto 0
  rw [map_zero] at ht
  filter_upwards [hp.eventually ho,ht.eventually hu] with x hx hv he
  by_contra h
  apply hx
  apply subset_closure
  exact ⟨witness j B x,⟨hv,he⟩,h,by rw [retrieve j B x h]; rfl⟩

theorem section_exists (dim : Frontier) (ha : AnalyticAt ℝ f 0)
    (hd : AtMost {x | f x = 0} r) (hs : r + size J ≤ size I) :
    ∃ B : J → I → ℝ, Fixed B ∧ ∀ᶠ x in 𝓝 0, f (matrix B ι x) = 0 → x = 0 := by
  choose U hu ht using fun j : J => dim f (fun v => axis j v j) (chart j)
    ha hd (free_size j hs) (Expr.var _) (chart_expr _)
  obtain ⟨B,hB,h⟩ := avoid _ (fun j => closed_front _ _ _) ht
  refine ⟨_,hB,?_⟩
  filter_upwards [eventually_all.mpr fun j => component B j (U j) (hu j) (h j)]
    with x hx he
  exact funext fun j => hx j he

end Dimension

end MatrixComplexity.LimitedRandomness
