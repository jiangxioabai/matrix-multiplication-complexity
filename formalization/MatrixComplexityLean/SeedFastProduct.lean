import MatrixComplexityLean.SeedRewire
import MatrixComplexityLean.SeedSampling

/-! # Rectangular upper bounds using the repository's work measure -/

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


theorem fast_provided (R : Rules F) (h : Provides p d q n) : Fast R p d q n n := by
  intro I P hc A B ha hb
  let f : ProductIn (Fin p) (Fin d) (Fin q) → Signal F I :=
    Sum.elim (fun z => A z.1 z.2) (fun z => B z.1 z.2)
  have hf : ∀ i, f i ∈ P := by rintro (i|j); exact ha _ _; exact hb _ _
  obtain ⟨c,hc',hd,hv⟩ := h.get (Fintype.card_fin p).le (Fintype.card_fin d).le
    (Fintype.card_fin q).le
  apply ((rewire (R:=R) c.program (hd rfl) hc f hf).budget hc' hc').select
  rintro _ ⟨z,rfl⟩
  refine ⟨c.port z,?_⟩
  change interpret f (polys c.program (c.port z)) = _
  rw [matrix_poly c (hd rfl) (fun x => (hv x trivial).2)]
  funext x
  simp only [interpret,polyProduct,map_sum,map_mul,MvPolynomial.eval₂Hom_X']
  rfl

theorem one_stage (L : Split p a r) (M : Split q b s)
    {A : Type} [Fintype A] [Nonempty A] {ε : ℝ}
    (hε : 0 ≤ ε) (he : ε < 1) (h : a*b ≤ Deck.threshold (size A) ε)
    (hf : Fast R r d s m n) :
    ∃ D : Deck A F p d q, Deck.Valid R D (uniform A) 1 ε ∧ Deck.Budget D m ∧
      ∀ i x, (D i x).work ≤ encWork (a*r) d (b*s) (bits (size A)) + n + r*s := by
  have hc := (Deck.criterion_uniform hε he le_rfl (Deck.target a b 1)).mpr
    (by simpa [Deck.target,← Nat.cast_mul] using h)
  simpa [cost,size] using build R L M (by decide : 0 < 1) hf hc

end Construction

end Machines

end MatrixComplexity.LimitedRandomness
