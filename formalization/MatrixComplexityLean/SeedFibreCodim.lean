import MatrixComplexityLean.SeedFibreTransverse
import MatrixComplexityLean.SeedFibreCost

/-! # Equation (12) implies a transverse section of the claimed size -/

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
open Dimension Slice
variable {R : Rules ℝ} {D : Deck A ℝ p d q} {u : XY p d q → ℝ} {s : Finset A}
local notation "ι" => RingHom.id ℝ

def MeasuredAt (R : Rules ℝ) (D : Deck A ℝ p d q) (u : XY p d q → ℝ) (s : Finset A) :=
  ∃ V : s → Set (XYZ p d q → ℝ), (∀ i : s, OnGraph D R u i.val (V i)) ∧
    ∀ᶠ z in 𝓝 u, ∃ a r : s → ℕ, p*q ≤ ∑ i, a i ∧ ∀ i,
      a i + r i ≤ p*q ∧ AtMost {e | translate z e ∈ V i} (r i)

def Measured (R : Rules ℝ) (D : Deck A ℝ p d q) (k : ℕ) :=
  ∀ᵐ u : XY p d q → ℝ, ∀ s ⊆ accept D (graphPoint u), s.card = k →
    MeasuredAt R D u s

theorem MeasuredAt.slice (dim : Frontier) (hr : R.ops=realOps) (hp : 0 < p)
    (hq : 0 < q) (hk : 0 < k) (hc : s.card = k) (h : MeasuredAt R D u s) :
    SliceAt R D u s (target p q k) := by
  obtain ⟨V,hV,hg⟩ := h
  have hs : Smooth R.ops := hr.symm ▸ real_smooth
  choose N H hH using fun i => (hV i).1.freeze hs
  rw [hr] at hH
  refine ⟨V,hV,?_⟩
  filter_upwards [hg,eventually_all.mpr (fun i => (hV i).2.1)] with z hz hv
  obtain ⟨a,r,ha,h⟩ := hz
  obtain ⟨i,hi⟩ := Geometry.pigeon _ (Nat.mul_pos hp hq) ha
  have hb : target p q k ≤ a i := (target_le hk).mpr (by simpa [size,hc] using hi)
  let f := fun e => (H i).res ι realOps (translate z e)
  have hf : AnalyticAt ℝ f 0 := by
    have he : (H i).valid ι realOps (translate z 0) := by
      rw [shift_zero]
      exact (hH i).valid _ (hv i)
    exact analyticAt_pi_iff.mpr fun j => (he.res real_smooth j).fun_comp (analytic_shift z)
  have ht := (analytic_shift z).continuousAt.tendsto
  rw [shift_zero] at ht
  have hd : AtMost {x | f x=0} (r i) :=
    (h i).2.mono (ht.eventually ((hH i).localize _ (hv i))) le_rfl
  have hl : r i + size (Fin (target p q k)) ≤ size (Zed p q) := by
    simp only [size,Zed,Fintype.card_prod,Fintype.card_fin]
    have := (h i).1
    omega
  obtain ⟨B,hB,hb⟩ := section_exists dim hf hd hl
  exact ⟨i,B,hB,hb.mono fun _ he hx => he ((hH i).holds _ hx)⟩

theorem Measured.sliced (dim : Frontier) (hr : R.ops=realOps) (hp : 0 < p)
    (hq : 0 < q) (hk : 0 < k) (h : Measured R D k) : Sliced R D k :=
  h.mono fun _ hu s hs hc => (hu s hs hc).slice dim hr hp hq hk hc

end Deck

end Machines

end MatrixComplexity.LimitedRandomness
