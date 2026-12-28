import MatrixComplexityLean.SeedLaw

/-! # An input-size lower bound on worst-input expected cost -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Deck
variable [RCLike F] {R : Rules F} [Fintype A] [Fintype I] [Fintype J]
  {c ε : ℝ} {u : XY p d q → F} {x : XYZ p d q → F}

variable {D : Deck A F p d q} {w : Law A}

theorem counted [DecidableEq I] (g : A → ℕ) (s : A → Finset I) (h : ∀ i, (s i).card ≤ 2*g i)
    (hw : ∀ j : I, c ≤ w.mass (Finset.univ.filter (fun i => j ∈ s i))) :
    (Fintype.card I : ℝ)*c ≤ 2*w.expected (fun i => g i) := by
  calc
    _ = ∑ _ : I, c := by simp
    _ ≤ ∑ j, w.mass (Finset.univ.filter (fun i => j ∈ s i)) :=
      Finset.sum_le_sum fun j _ => hw j
    _ = ∑ i : A, (s i).card * w.wt i := by
      simp only [Law.mass,Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      simp
    _ ≤ _ := by
      rw [Law.expected,Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have ht : ((s i).card : ℝ) ≤ 2*g i := by exact_mod_cast h i
      exact (mul_le_mul_of_nonneg_right ht (w.pos i)).trans_eq (by ring)

theorem Stable.touches (h : Stable R D u) (hr : R.free=false) :
    ∃ s : A → Finset (XYZ p d q), ∀ i, (s i).card ≤ 2*(D i (graphPoint u)).work ∧
      ∀ j ∉ s i, D i (graphPoint u + basisV F j) = D i (graphPoint u) := by
  let good (i : A) (s : Finset (XYZ p d q)) := s.card ≤ 2*(D i (graphPoint u)).work ∧
    ∀ j ∉ s, D i (graphPoint u + basisV F j) = D i (graphPoint u)
  suffices ∀ i, ∃ s, good i s by
    choose s hs using this
    exact ⟨s,hs⟩
  intro i
  obtain ⟨V,⟨P,hp⟩,hx,he⟩ := h i
  obtain ⟨s,hs,_,hv⟩ := hp.touch hr
  refine ⟨s,hs,fun j hj => he _ (hv _ hx.self_of_nhds _ ?_)⟩
  intro k hk
  simp [basisV,show j ≠ k from fun he => hj (he ▸ hk)]

def entries (p d q : ℕ) := p*d + d*q + p*q

theorem input_cost (h : Valid R D w c ε) (hr : R.free=false)
    (hp : 0 < p) (hq : 0 < q) (hs : Stable R D u) (hu : ∀ i, u i ≠ 0) :
    (entries p d q : ℝ)*(c-ε) ≤ 2*w.expected (fun i => (D i (graphPoint u)).work) := by
  obtain ⟨s,hs⟩ := hs.touches hr
  have he : entries p d q = Fintype.card (XYZ p d q) := by simp [entries,XYZ,XY,Raw,Zed]
  rw [he]
  apply counted (fun i => (D i (graphPoint u)).work) s (fun i => (hs i).1)
  intro j
  apply w.gap _ (h.complete _ (correct_graph u))
  apply le_trans _ (h.sound _ (changed hp hq hu j))
  apply w.mono
  intro i hi
  obtain ⟨hi,hm⟩ := Finset.mem_sdiff.mp hi
  have hj : j ∉ s i := fun h => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  rwa [mem,(hs i).2 j hj,← mem]

variable [MeasureSpace F] [BorelSpace F] [IsLocallyFiniteMeasure (volume : Measure F)]
    [Measure.IsAddLeftInvariant (volume : Measure F)]

theorem Valid.ae_input (h : Valid R D w c ε) (hs : Smooth R.ops) (hr : R.free=false)
    (hp : 0 < p) (hq : 0 < q) :
    ∀ᵐ u : XY p d q → F, (entries p d q : ℝ)*(c-ε) ≤
      2*w.expected (fun i => (D i (graphPoint u)).work) := by
  filter_upwards [h.generic hs,generic_nonzero (XY p d q)] with u hu hh
  exact input_cost h hr hp hq hu hh

end Deck

end Machines

end MatrixComplexity.LimitedRandomness
