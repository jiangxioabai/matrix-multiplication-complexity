import MatrixComplexityLean.SeedCoinReading

/-! # Countably many accepting leaves of a fair-bit computation -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Coin
open Deck Construction Rates Real
variable {a b c t u x y z η B D E G H J K M S T U V W X Y Z : ℝ}
    {s t₀ : Finset A} {f : A → ℕ}

/-- Record only the accepting leaves. Each specifies all its comparison
outcomes and a cylinder of tapes of measure 2^(-depth). On a given
input the cylinders of the active leaves are disjoint. For a lower
bound we can drop the prefix condition and even the rejection paths.
The scalar histories are still required and may depend on all earlier
comparisons and bits. -/
structure Tape (A : Type) (p d q : ℕ) where
  depth : A → ℕ
  bill : A → Bill
  yes : ∀ i, (bill i).accept = true
  region : A → Set (XYZ p d q → ℝ)
  path : ∀ i, Transcript (realRules false) (region i) (bill i)

namespace Tape
variable (P : Tape A p d q) (x₀ : XYZ p d q → ℝ)
def live (s : Finset A) := ∀ i ∈ s, x₀ ∈ P.region i
def gates (i : A) := (P.bill i).gates
def work (i : A) := (P.bill i).work

/-- Expected bounds are tested against every finite partial sum, including
when the full nonnegative series could be infinite. -/
def Mean (g : A → ℕ) (B : ℝ) := ∀ x s, P.live x s → pay s P.depth (fun i => g i) ≤ B
def Limit (g : A → ℕ) (B : ℝ) := ∀ x i, x ∈ P.region i → (g i:ℝ) ≤ B

structure Valid (c ε : ℝ) : Prop where
  complete : ∀ x, Correct x → ∀ u < c, ∃ s, P.live x s ∧ u < mass s P.depth
  sound : ∀ x, ¬Correct x → ∀ s, P.live x s → mass s P.depth ≤ ε

def Stable (u : XY p d q → ℝ) :=
  ∀ i, graphPoint u ∈ P.region i → ∀ᶠ z in 𝓝 u, graphPoint z ∈ P.region i

theorem generic [Countable A] : ∀ᵐ u : XY p d q → ℝ, P.Stable u :=
  ae_all_iff.mpr fun i => (P.path i).generic real_smooth

variable {P} {u₀ : XY p d q → ℝ}

theorem Valid.family (h : P.Valid c ε) (hu : P.Stable u₀) (hs : P.live (graphPoint u₀) s)
    (hm : ε < mass s P.depth) :
    ∃ N, ∃ H : Collection realOps s p d q N (fun i => P.gates i.val), Isolates realOps H u₀ := by
  refine freeze_together (fun i : s => P.region i) (fun i => P.bill i) real_smooth
    (R:=realRules false) rfl (fun i => P.path i) (fun i => hu i (hs _ i.2)) ?_
  intro z hz
  by_contra he
  exact hm.not_ge (h.sound z he s (fun i hi => hz ⟨i,hi⟩))

end Tape

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
