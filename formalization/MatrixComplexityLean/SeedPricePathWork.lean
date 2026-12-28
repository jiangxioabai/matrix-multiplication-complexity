import MatrixComplexityLean.SeedPriceAverage
import MatrixComplexityLean.SeedCoinZero

/-! # Costs of countable fair-bit trees on finite subcollections of their accepting leaves -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Accounting
open Deck Geometry
open Coin
variable {P : Tape A p d q} {u : XY p d q → ℝ}
  {s : Finset A} {B W c ε : ℝ}

def depends (P : Tape A p d q) (u : XY p d q → ℝ) (s : Finset A) (i : XYZ p d q) :=
  s.filter fun j => i ∈ flags u (P.region j)

theorem path_mass (h : P.Valid c ε) (hp : 0 < p) (hq : 0 < q) (hu : ∀ i, u i ≠ 0)
    (hs : P.live (graphPoint u) s) (i : XYZ p d q) :
    mass s P.depth-ε ≤ mass (depends P u s i) P.depth := by
  let t := depends P u s i
  have ht : t ⊆ s := Finset.filter_subset _ _
  have hh : ∀ᶠ n in atTop, P.live (tweak u i n) (s \ t) := by
    apply (eventually_all_finset _).mpr
    intro j hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hj
    by_contra hn
    exact h₂ (Finset.mem_filter.mpr ⟨h₁,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hs j h₁,hn⟩⟩)
  obtain ⟨n,hn⟩ := hh.exists
  have he := h.sound _ (incorrect hp hq hu i n) _ hn
  have hf : mass (s \ t) P.depth + mass t P.depth = mass s P.depth := Finset.sum_sdiff ht
  change _ ≤ mass t P.depth
  linarith

theorem path_gates (h : P.Valid c ε) (hp : 0 < p) (hq : 0 < q) (hu : ∀ i, u i ≠ 0)
    (hs : P.live (graphPoint u) s) (hc : ∀ i, Charged u (P.region i) (P.bill i))
    (hm : P.Mean P.gates B) : (mass s P.depth-ε)*d ≤ B := by
  let i : XYZ p d q := .inr (⟨0,hp⟩,⟨0,hq⟩)
  let t := depends P u s i
  have ht : t ⊆ s := Finset.filter_subset _ _
  apply (mul_le_mul_of_nonneg_right (path_mass h hp hq hu hs i) (Nat.cast_nonneg _)).trans
  apply le_trans _ (hm _ t (fun j hj => hs _ (ht hj)))
  rw [mass,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((hc j).1
    ⟨i,(Finset.mem_filter.mp hj).2⟩)) (prob_pos _).le

theorem path_work (h : P.Valid c ε) (hp : 0 < p) (hq : 0 < q) (hu : ∀ i, u i ≠ 0)
    (hs : P.live (graphPoint u) s) (hc : ∀ i, Charged u (P.region i) (P.bill i))
    (hm : P.Mean P.work W) :
    2*(d:ℝ)*(Deck.entries p d q * (mass s P.depth-ε)) ≤ (2*d+1)*W := by
  have h₁ : (Deck.entries p d q:ℝ)*(mass s P.depth-ε) ≤
      ∑ j ∈ s, (flags u (P.region j)).card * prob (P.depth j) := by
    calc
      _ = ∑ _ : XYZ p d q, (mass s P.depth-ε) := by
        simp [Deck.entries,XYZ,XY,Raw,Zed,mul_sub]
      _ ≤ ∑ i, mass (depends P u s i) P.depth :=
        Finset.sum_le_sum fun i _ => path_mass h hp hq hu hs i
      _ = _ := by
        simp only [mass,depends,Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← Finset.sum_filter]
        simp
  apply le_trans (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*(d:ℝ)))
  apply le_trans _ (mul_le_mul_of_nonneg_left (hm _ _ hs) (by positivity))
  rw [pay,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hh : 2*(d:ℝ)*(flags u (P.region i)).card ≤ (2*d+1)*P.work i :=
    by exact_mod_cast (hc i).2
  linarith [mul_le_mul_of_nonneg_right hh (prob_pos (P.depth i)).le]

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
