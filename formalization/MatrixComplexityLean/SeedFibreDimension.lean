import MatrixComplexityLean.SeedFibreTypes

/-! # Local dimension by linear projections and the o-minimal frontier inequality -/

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

def AtMost (E : Set (I → ℝ)) (r : ℕ) :=
  ∃ U ∈ 𝓝 (0 : I → ℝ), ∀ {b : ℕ}, r < b →
    ∀ P : MapV ℝ I (Fin b), interior (P '' (E ∩ U)) = ∅

theorem AtMost.mono {V : Set (I → ℝ)} (h : AtMost E r) (he : ∀ᶠ x in 𝓝 0, x ∈ V → x ∈ E)
    (hr : r ≤ s) : AtMost V s := by
  obtain ⟨U,hu,h⟩ := h
  refine ⟨U ∩ {x | x ∈ V → x ∈ E},inter_mem hu he,fun hb P => ?_⟩
  apply Set.eq_empty_of_subset_empty
  rw [← h (hr.trans_lt hb) P]
  apply interior_mono
  exact Set.image_mono fun x hx => ⟨hx.2.2 hx.1,hx.2.1⟩

/-- Limit values at height zero of a parametrized family with nonzero height. -/
def front (E : Set (I → ℝ))
    (h : (I ⊕ X → ℝ) → ℝ) (g : (I ⊕ X → ℝ) → J → ℝ) :=
  {b : J → ℝ | ((0:ℝ),b) ∈ closure {p | ∃ v, (v ∘ Sum.inl) ∈ E ∧ h v ≠ 0 ∧
      p = (h v,g v)}}

theorem closed_front (E : Set (I → ℝ))
    (h : (I ⊕ X → ℝ) → ℝ) (g : (I ⊕ X → ℝ) → J → ℝ) :
    IsClosed (front E h g) :=
  isClosed_closure.preimage (continuous_const.prodMk continuous_id)

/-- Dimension of images and strict dimension drop at the frontier
(van den Dries and Miller, 4.7). A germ of an analytic zero set may be
confined to a compact box on which its defining functions are restricted
analytic. The extra coordinates are free. The height-zero slice is disjoint
from the image and is contained in its frontier. -/
def Frontier : Prop :=
  ∀ {I X J A : Type} [Fintype I] [Fintype X] [Fintype J] [Fintype A] {r : ℕ}
    (f : (I → ℝ) → A → ℝ) (h : (I ⊕ X → ℝ) → ℝ) (g : (I ⊕ X → ℝ) → J → ℝ),
    AnalyticAt ℝ f 0 → AtMost {x | f x=0} r → r + size X ≤ size J →
    Expr realOps (fun t : Sample ℝ (I ⊕ X) => h t.2) →
    ExprVec realOps (fun t : Sample ℝ (I ⊕ X) => g t.2) →
    ∃ U ∈ 𝓝 (0 : I → ℝ), interior (front {x ∈ U | f x=0} h g) = ∅

end Dimension

end MatrixComplexity.LimitedRandomness
