import MatrixComplexityLean.SeedChangeInput

/-! # A finite law with pointwise completeness and soundness -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

structure Law (A : Type) [Fintype A] where
  wt : A → ℝ
  pos : ∀ i, 0 ≤ wt i
  total : ∑ i, wt i = 1

variable [RCLike F] {R : Rules F} [Fintype A] [Fintype I] [Fintype J]
  {c ε : ℝ} {u : XY p d q → F} {x : XYZ p d q → F}

def Law.mass (w : Law A) (s : Finset A) := ∑ i ∈ s, w.wt i
def Law.expected (w : Law A) (f : A → ℝ) := ∑ i, w.wt i * f i

def uniform (A : Type) [Fintype A] [Nonempty A] : Law A where
  wt _ := 1 / (Fintype.card A : ℝ)
  pos _ := by positivity
  total := by
    have h : (Fintype.card A : ℝ) ≠ 0 := by positivity
    simp [h]

namespace Law
variable (w : Law A) {s t : Finset A}

theorem mono (h : s ⊆ t) : w.mass s ≤ w.mass t :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => w.pos i)

theorem nonneg (s : Finset A) : 0 ≤ w.mass s := Finset.sum_nonneg fun i _ => w.pos i

@[simp] theorem all : w.mass Finset.univ = 1 := w.total

theorem bound (s : Finset A) : w.mass s ≤ 1 :=
  (w.mono (Finset.subset_univ _)).trans_eq w.all

theorem gap (s : Finset A) (h : c ≤ w.mass s) (g : w.mass (s \ t) ≤ ε) :
    c-ε ≤ w.mass t := by
  have hi := w.mono (Finset.inter_subset_right (s₁:=s) (s₂:=t))
  have he : w.mass (s \ t) + w.mass (s ∩ t) = w.mass s :=
    (add_comm _ _).trans (Finset.sum_inter_add_sum_sdiff s t w.wt)
  linarith

theorem lower (s : Finset A) (f : A → ℝ) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i ∈ s, c ≤ f i) : w.mass s * c ≤ w.expected f := by
  rw [mass,Finset.sum_mul]
  exact (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (w.pos i)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => mul_nonneg (w.pos i) (hf i)))

theorem upper {f : A → ℝ} (hf : ∀ i, f i ≤ c) : w.expected f ≤ c :=
  (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hf i) (w.pos i)).trans_eq (by rw [← Finset.sum_mul,w.total,one_mul])

theorem equal [Nonempty A] (s : Finset A) :
    (uniform A).mass s = s.card / (Fintype.card A : ℝ) := by
  simp [mass,uniform,div_eq_mul_inv]

end Law

abbrev Deck (A F : Type) (p d q : ℕ) := A → (XYZ p d q → F) → Bill

namespace Deck

def accept (D : Deck A F p d q) (x : XYZ p d q → F) :=
  Finset.univ.filter (fun i => (D i x).accept = true)

@[simp] theorem mem (D : Deck A F p d q) (i : A) :
    i ∈ accept D x ↔ (D i x).accept = true := by simp [accept]

structure Valid (R : Rules F) (D : Deck A F p d q) (w : Law A) (c ε : ℝ) : Prop where
  computes : ∀ i, Computes R (D i)
  complete : ∀ x, Correct x → c ≤ w.mass (accept D x)
  sound : ∀ x, ¬Correct x → w.mass (accept D x) ≤ ε

def Stable (R : Rules F) (D : Deck A F p d q) (u : XY p d q → F) :=
  ∀ i, Located R (D i) u

variable {D : Deck A F p d q} {w : Law A}
variable [MeasureSpace F] [BorelSpace F] [IsLocallyFiniteMeasure (volume : Measure F)]
    [Measure.IsAddLeftInvariant (volume : Measure F)]

theorem Valid.generic (h : Valid R D w c ε) (hs : Smooth R.ops) :
    ∀ᵐ x : XY p d q → F, Stable R D x :=
  ae_all_iff.mpr fun i => (h.computes i).generic hs

end Deck

end Machines

end MatrixComplexity.LimitedRandomness
