import MatrixComplexityLean.SeedThinQuadratic

/-! # A register implementation with two explicit equality tests per seed -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Thin
open Construction

variable {ρ : Rules ℝ}

def Two (ρ : Rules ℝ) (m n : ℕ) (f g : Signal ℝ (XYZ p d q)) :=
  Quadratic f ∧ Quadratic g ∧ Can ρ (start ℝ (XYZ p d q)) m n ({f} ∪ {g})

theorem two_checks {f g : Signal ℝ (XYZ p d q)} (h : Two ρ m n f g) :
    Checks ρ m (n+2) (fun x => f x=0 ∧ g x=0) := by
  let u : Bool → Signal ℝ (XYZ p d q) := fun b => if b then f else g
  have hh := h.2.2.keep.check u (fun _ => 0)
    (by intro i; cases i <;> simp [u]) (fun _ => Or.inl (Can.initial 0))
  simpa [u,size,and_comm] using! hh

variable [Fintype A] [Nonempty A]

def System (ρ : Rules ℝ) (A : Type) [Fintype A] (p d q m n : ℕ) (ε : ℝ) :=
  ∃ f g : A → Signal ℝ (XYZ p d q), (∀ i, Two ρ m n (f i) (g i)) ∧
    (∀ x, Correct x → ∀ i, f i x = 0 ∧ g i x = 0) ∧
    ∀ x (s : Finset A), Deck.threshold (size A) ε ≤ s.card →
      (∀ i ∈ s, f i x=0 ∧ g i x=0) → Correct x

theorem System.implements (h : System ρ A p d q m n ε) (he : 0 ≤ ε) :
    ∃ D : Deck A ℝ p d q, Deck.Valid ρ D (uniform _) 1 ε ∧
      Deck.Budget D m ∧ ∀ i x, (D i x).work ≤ n+2 := by
  obtain ⟨f,g,h,ht,hh⟩ := h
  choose D hc hd using fun i => two_checks (h i)
  refine ⟨D,⟨hc,?_,?_⟩,fun i x => (hd i x).2.1,fun i x => (hd i x).2.2⟩
  · intro x hx
    rw [← (uniform A).all]
    exact Law.mono _ fun i _ => (Deck.mem _ _).mpr ((hd i x).1.mpr (ht x hx i))
  intro x hx
  by_contra! hb
  exact hx (hh x _ ((Deck.cut he _).mp hb)
    (fun i hi => (hd i x).1.mp ((Deck.mem _ _).mp hi)))

variable [Fintype I] {d : I → ℕ} {f : (I → ℝ) → ℝ}

def sample (N : Nodes A) (d : I → ℕ) (i : A) (j : I) : ℝ :=
  points d (Fintype.equivFin I).symm N i j

theorem sample_short (N : Nodes A) (d : I → ℕ) (i : A) (j : I) :
    Short (bits (size A)) (sample N d i j) := small_points _ _ _ _ _

theorem decoded (N : Nodes A) {s : Finset A}
    (hf : Degree d f) (hs : volume d ≤ s.card) (he : ∀ i ∈ s, f (sample N d i) = 0) :
    ∀ x, f x=0 := hf.interpolate N (Fintype.equivFin I).symm hs he

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
