import MatrixComplexityLean.SeedPathStability

/-! # The bill and the accepting transcript on a common graph neighborhood -/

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
variable [MeasureSpace F] [BorelSpace F] [IsLocallyFiniteMeasure (volume : Measure F)]
    [Measure.IsAddLeftInvariant (volume : Measure F)]

def Located (R : Rules F) (out : (XYZ p d q → F) → Bill) (u : XY p d q → F) :=
  ∃ V, Transcript R V (out (graphPoint u)) ∧ (∀ᶠ z in 𝓝 u, graphPoint z ∈ V) ∧
    ∀ x ∈ V, out x = out (graphPoint u)

theorem Tree.generic (h : Tree R out U P m n) (hs : Smooth R.ops) (hh : History R U P m n) :
    ∀ᵐ x : XY p d q → F, graphPoint x ∈ U → Located R out x := by
  induction h with
  | @leaf U P m n b he =>
    have ht : Transcript R U ⟨b,m,n⟩ := ⟨P,hh⟩
    filter_upwards [ht.generic hs] with x hx hu
    unfold Located
    rw [he _ hu]
    exact ⟨U,ht,hx hu,he⟩
  | step st _ ih => exact ih (hh.step st)
  | @compare U P m n f g hf hg _ _ _ hl he hr =>
    filter_upwards [hl (hh.test hf hg (Or.inr (Or.inl rfl))),
      he (hh.test hf hg (Or.inl rfl)),hr (hh.test hf hg (Or.inr (Or.inr rfl)))]
      with x h1 h2 h3 hx
    rcases either R (f (graphPoint x)-g (graphPoint x)) with h|h|h
    · exact h1 ⟨hx,h⟩
    · exact h2 ⟨hx,h⟩
    exact h3 ⟨hx,h⟩

theorem Computes.generic (h : Computes R out) (hs : Smooth R.ops) :
    ∀ᵐ x : XY p d q → F, Located R out x :=
  (Tree.generic h hs .empty).mono fun _ hh => hh (mem_univ _)

theorem Located.path (h : Located R out u) (hs : Smooth R.ops) :
    ∃ k, ∃ S : Straight F (XYZ p d q) (Fin k) (out (graphPoint u)).gates,
      ∀ᶠ x in 𝓝 u, S.valid (RingHom.id F) R.ops (graphPoint x) ∧
      S.res (RingHom.id F) R.ops (graphPoint x) = 0 ∧
      ∀ᶠ e in 𝓝 (0 : Zed p q → F), S.res (RingHom.id F) R.ops (translate x e) = 0 →
        out (translate x e) = out (graphPoint u) := by
  obtain ⟨V,hv,hx,ho⟩ := h
  obtain ⟨k,S,hS⟩ := hv.freeze hs
  refine ⟨k,S,?_⟩
  filter_upwards [hx] with x hh
  refine ⟨hS.valid _ hh,hS.holds _ hh,?_⟩
  have ht := (analytic_shift x).continuousAt.tendsto
  rw [shift_zero] at ht
  filter_upwards [ht.eventually (hS.localize _ hh)] with e he hr
  exact ho _ (he hr)

end Machines

end MatrixComplexity.LimitedRandomness
