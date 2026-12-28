import MatrixComplexityLean.SeedDisk

/-! # Choosing a squared radius fixed by every base derivative -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

open Link
def Invariant (R : ℝ) :=
  ∀ {K : Type} [Field K] (σ : ℝ →+* K) (δ : Motion K), δ (σ R) = 0

theorem inv_radius (n : ℕ) : Invariant (1 / ((n:ℝ)+1)) := by
  intro K _ σ δ
  have hp : σ ((n:ℝ)+1) ≠ 0 := (map_ne_zero σ).mpr (by positivity)
  have hn (m : ℕ) : δ (σ (m:ℝ)) = 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ,map_add,δ.add,ih,map_one,δ.one,add_zero]
  rw [map_div₀,δ.quot _ hp (by rw [map_add,δ.add,hn,map_one,δ.one,add_zero]),
    map_one,δ.one,zero_div]

theorem small_disk {P : (I → ℝ) → Prop} (h : ∀ᶠ x in 𝓝 0, P x) :
    ∃ R, 0 < R ∧ Invariant R ∧ ∀ x ∈ disk I R, P x := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show (0:ℝ)<ε^2 by positivity)
  refine ⟨1/((n:ℝ)+1),by positivity,inv_radius n,?_⟩
  intro x hx
  apply he
  rw [Metric.mem_ball,dist_zero_right]
  apply lt_of_le_of_lt _ ((Real.sqrt_lt (x:=1/((n:ℝ)+1)) (by positivity) hε.le).mpr hn)
  exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => by
    rw [Real.norm_eq_abs]; exact radius hx i

theorem disk_down {R S : ℝ} (h : R ≤ S) {x : I → ℝ} (hx : x ∈ disk I R) :
    x ∈ disk I S := (show dp x x ≤ R from hx).trans h

theorem Invariant.min {r s : ℝ} (hr : Invariant r) (hs : Invariant s) :
    Invariant (min r s) := by
  rcases le_total r s with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

def Coordinates.expand {C : Finset ℝ} {u : I → ℝ} {w : J → ℝ}
    (b : Coordinates realOps K I J C u w) {r : ℝ} (h : Invariant r) :
    Coordinates realOps K I J (insert r C) u w :=
  { b with
    constants := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact ⟨fun i => h _ _,fun j => h _ _⟩
      · exact b.constants _ ha }

end MatrixComplexity.LimitedRandomness
