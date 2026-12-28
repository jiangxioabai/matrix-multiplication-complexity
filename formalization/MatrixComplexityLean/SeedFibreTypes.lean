import MatrixComplexityLean.SeedSliceLocal
import MatrixComplexityLean.SeedTailBound

/-! # Accepting germs and the stronger real fibre hypotheses -/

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
open Slice
variable [Fintype A] {R : Rules ℝ} {D : Deck A ℝ p d q} {w : Law A}
  {u : XY p d q → ℝ} {c ε : ℝ} {s : Finset A}

def OnGraph (D : Deck A ℝ p d q) (R : Rules ℝ) (u : XY p d q → ℝ) (i : A)
    (V : Set (XYZ p d q → ℝ)) :=
  Transcript R V (D i (graphPoint u)) ∧ (∀ᶠ z in 𝓝 u, graphPoint z ∈ V) ∧
    ∀ x ∈ V, D i x = D i (graphPoint u)

/-- An accepting trace with locally affine output germ satisfies this condition.
It also suffices for the whole per-seed acceptance set to have that property.
The subspace may vary with both input factors. -/
def AffineAt (R : Rules ℝ) (D : Deck A ℝ p d q) (u : XY p d q → ℝ) :=
  ∀ i ∈ accept D (graphPoint u), ∃ V, OnGraph D R u i V ∧
    ∀ᶠ z in 𝓝 u, ∃ W : Subspace (Zed p q), ∀ᶠ e in 𝓝 0,
      (translate z e ∈ V → e ∈ W) ∧ (e ∈ W → i ∈ accept D (translate z e))

def Affine (R : Rules ℝ) (D : Deck A ℝ p d q) := ∀ᵐ u, AffineAt R D u

def SliceAt (R : Rules ℝ) (D : Deck A ℝ p d q) (u : XY p d q → ℝ)
    (s : Finset A) (n : ℕ) :=
  ∃ V : s → Set (XYZ p d q → ℝ), (∀ i : s, OnGraph D R u i.val (V i)) ∧
    ∀ᶠ z in 𝓝 u, ∃ (i : s) (B : Fin n → Zed p q → ℝ), Fixed B ∧
      ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), translate z (matrix B (RingHom.id ℝ) x) ∈ V i → x = 0

def Sliced (R : Rules ℝ) (D : Deck A ℝ p d q) (k : ℕ) :=
  ∀ᵐ u : XY p d q → ℝ, ∀ s ⊆ accept D (graphPoint u), s.card = k →
    SliceAt R D u s (target p q k)

theorem Valid.affine_slice (h : Valid R D w c ε) (hp : 0 < p) (hq : 0 < q)
    (hu : AffineAt R D u) (ha : s ⊆ accept D (graphPoint u)) (hw : ε < w.mass s)
    (hs : s.card = k) (hk : 0 < k) : SliceAt R D u s (target p q k) := by
  choose V hv hh using fun i : s => hu i (ha i.property)
  refine ⟨V,hv,?_⟩
  filter_upwards [eventually_all.mpr hh] with z hz
  choose W hW using hz
  have hc : p*q ≤ ∑ i, codim (W i) := by
    suffices size (Zed p q) ≤ ∑ i, codim (W i) by simpa [size,Zed]
    apply linear_size
    filter_upwards [eventually_all.mpr hW] with e he h₀
    apply (correct_translate z e).mp
    by_contra hbad
    exact hw.not_ge ((w.mono (fun i hi => (he ⟨i,hi⟩).2 (h₀ _))).trans (h.sound _ hbad))
  obtain ⟨i,hi⟩ := Geometry.pigeon _ (Nat.mul_pos hp hq) hc
  have hb : target p q k ≤ codim (W i) := (target_le hk).mpr (by simpa [size,hs] using hi)
  obtain ⟨B,hf,hb⟩ := transverse _ hb
  refine ⟨i,B,hf,?_⟩
  have ht := (matrix B (RingHom.id ℝ)).continuous_of_finiteDimensional.tendsto 0
  rw [map_zero] at ht
  exact (ht.eventually (hW i)).mono fun x hx he => hb x (hx.1 he)

end Deck

end Machines

end MatrixComplexity.LimitedRandomness
