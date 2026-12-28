import MatrixComplexityLean.SeedBuilt

/-! # A single polynomial arc for finitely many directional derivatives -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Arcs
open Asymptotics
variable [Fintype I] [Fintype J]

variable {T : Type} [Fintype T]

def Live (f : T → (J → ℝ) → ℝ) (v : J → ℝ) :=
  ∃ i, ¬∀ᶠ t in 𝓝 (0:ℝ), f i (t • v)=0

theorem simultaneous (f : T → (J → ℝ) → ℝ) (y : I → J → ℝ)
    (hf : ∀ i, AnalyticAt ℝ (f i) 0) (hz : ∀ i, f i 0=0) (hl : ∀ i, Live f (y i))
    (s : Finset I) :
    ∃ (e : ℝ → J → ℝ) (k : ℕ), Built y e ∧ 0 < k ∧
      (∀ j, BoundedBy k (fun t => f j (e t))) ∧
      ∀ i ∈ s, ∃ j, ¬BoundedBy k (fun t => testSlope (f j) (y i) (e t)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,1,.zero,by decide,fun j => ⟨0,le_rfl,?_⟩,by simp⟩
    simp [hz]
  | @insert i s _ ih =>
    obtain ⟨e,k,h,hk,hs,he⟩ := ih
    let F (j : T) (z : Plane) := f j (extend e (y i) z)
    let G (j : T) (z : Plane) := testSlope (f j) (y i) (extend e (y i) z)
    obtain ⟨l,hn⟩ := hl i
    obtain ⟨N,a,b,hN,ha,hb,hbN,hh⟩ := upgrade F G hk
      (fun j => h.partial_test (hf j) _) (fun j => h.slope (hf j) _ _)
      (fun j => by simp only [F,h.start,hz]) (fun j => by simpa [F] using hs j)
      ⟨l,by simpa [F,extend,h.origin] using hn⟩

    have keep : ∀ᶠ c : ℕ in atTop, ∀ r ∈ s, ∃ j, ¬BoundedBy (b*k)
        (fun t => testSlope (f j) (y r) (extend e (y i) (t^b,(c:ℝ)*t^a))) := by
      apply (eventually_all_finset s).mpr
      intro r hr
      obtain ⟨j,hj⟩ := he r hr
      filter_upwards [persist (h.slope (hf j) (y i) (y r)) (by simpa using hj)
        ha hb hN hbN] with c hc
      exact ⟨j,hc⟩
    obtain ⟨c,⟨h1,h2⟩,h3⟩ := (hh.and keep).exists
    refine ⟨_,b*k,h.shift i a b c ha hb,Nat.mul_pos hb hk,h1,?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact h2
    exact h3 r hr

end Arcs

end MatrixComplexity.LimitedRandomness
