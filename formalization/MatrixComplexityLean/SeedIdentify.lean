import MatrixComplexityLean.SeedInputCost
import MatrixComplexityLean.SeedJointRecovery

/-! # Any accepting subfamily above the error allowance identifies the product -/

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

abbrev Collection (o : Alphabet F) (A : Type) (p d q : ℕ) (N M : A → ℕ) :=
  (i : A) → Straight F (XYZ p d q) (Fin (N i)) (M i)

def Isolates (o : Alphabet F) {N M : A → ℕ} (H : Collection o A p d q N M)
    (u : XY p d q → F) := ∀ᶠ x in 𝓝 u,
  (∀ i, (H i).valid (RingHom.id F) o (graphPoint x) ∧
    (H i).res (RingHom.id F) o (graphPoint x) = 0) ∧
  ∀ᶠ e in 𝓝 (0 : Zed p q → F),
    (∀ i, (H i).res (RingHom.id F) o (translate x e) = 0) → e = 0

/-- In this lemma the index type can also be a finite set of adaptive
transcripts on disjoint bit cylinders. -/
theorem freeze_together {o : Alphabet F} (V : A → Set (XYZ p d q → F))
    (b : A → Bill) (hs : Smooth o) (hr : R.ops = o)
    (h : ∀ i, Transcript R (V i) (b i))
    (hg : ∀ i, ∀ᶠ x in 𝓝 u, graphPoint x ∈ V i)
    (hi : ∀ z, (∀ i, z ∈ V i) → Correct z) :
    ∃ N, ∃ H : Collection o A p d q N (fun i => (b i).gates), Isolates o H u := by
  subst o
  choose N S hS using fun i => (h i).freeze hs
  refine ⟨N,S,?_⟩
  filter_upwards [eventually_all.mpr hg] with x hx
  refine ⟨fun i => ⟨(hS i).valid _ (hx i),(hS i).holds _ (hx i)⟩,?_⟩
  have ht := (analytic_shift x).continuousAt.tendsto
  rw [shift_zero] at ht
  filter_upwards [eventually_all.mpr fun i => ht.eventually ((hS i).localize _ (hx i))]
    with e he hh
  exact (correct_translate x e).mp (hi _ (fun i => he i (hh i)))

def gates (D : Deck A F p d q) (u : XY p d q → F) (s : Finset A) (i : s) :=
  (D i (graphPoint u)).gates

theorem Valid.identifies (h : Valid R D w c ε) (hs : Smooth R.ops) (hu : Stable R D u)
    {s : Finset A} (ha : s ⊆ accept D (graphPoint u)) (hw : ε < w.mass s) :
    ∃ N, ∃ H : Collection R.ops s p d q N (gates D u s), Isolates R.ops H u := by
  choose V hv hg he using fun i : s => hu i
  apply freeze_together V (fun i : s => D i (graphPoint u)) hs rfl hv hg
  intro z hz
  by_contra h0
  apply (not_le.mpr hw)
  refine (w.mono ?_).trans (h.sound z h0)
  intro i hi
  have hh : D i z = D i (graphPoint u) := he ⟨i,hi⟩ z (hz ⟨i,hi⟩)
  rw [mem,hh,← mem]
  exact ha hi

theorem Isolates.real {M N : A → ℕ} {H : Family A p d q M N} {u : XY p d q → ℝ}
    (h : Isolates realOps H u) : Family.Identifying H := by
  refine ⟨u,?_⟩
  filter_upwards [h,eventually_eventually_nhds.mpr h] with x hx hn
  exact ⟨fun i => (hx.1 i).1,hn.mono fun _ h i => (h.1 i).2,hx.2⟩

end Deck

end Machines

end MatrixComplexity.LimitedRandomness
