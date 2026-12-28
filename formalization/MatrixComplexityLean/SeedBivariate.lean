import MatrixComplexityLean.SeedSmooth

/-! # Expanding an analytic jet in two real parameters -/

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
abbrev Plane := ℝ × ℝ
abbrev Series := FormalMultilinearSeries ℝ Plane ℝ

def axes (s : Finset (Fin n)) : Fin n → Plane :=
  s.piecewise (fun _ => (0,1)) (fun _ => (1,0))

def entry (P : Series) (n j : ℕ) :=
  ∑ s : Finset (Fin n) with s.card=j, P n (axes s)

theorem expand_axis (P : Series) (s : Finset (Fin n)) (x y : ℝ) :
    P n (s.piecewise (fun _ => (0,y)) (fun _ => (x,0))) =
      P n (axes s)*x^(n-s.card)*y^s.card := by
  let a := fun i => if i ∈ s then y else x
  have h : s.piecewise (fun _ => ((0,y) : Plane)) (fun _ => (x,0)) =
      (fun i => a i • axes s i) := by
    funext i; by_cases he : i ∈ s <;> simp [axes,a,he]
  rw [h,(P n).map_smul_univ]
  have hg : ∏ i, a i = y^s.card*x^(n-s.card) := by
    unfold a
    rw [Finset.prod_ite,show Finset.univ.filter (fun i => i ∈ s) = s by ext; simp,
      show Finset.univ.filter (fun i => i ∉ s) = sᶜ by ext; simp]
    simp [Finset.card_compl]
  rw [hg,smul_eq_mul]; ring

theorem expand_all (P : Series) (n : ℕ) (x y : ℝ) :
    P n (fun _ => (x,y)) = ∑ j ∈ Finset.range (n+1), entry P n j*x^(n-j)*y^j := by
  rw [show (fun _ : Fin n => ((x,y) : Plane)) =
    (fun _ => ((0,y):Plane)) + (fun _ => ((x,0):Plane)) by ext <;> simp,
    (P n).map_add_univ]
  simp_rw [expand_axis]
  have he : ∀ s ∈ (Finset.univ : Finset (Finset (Fin n))), s.card ∈ Finset.range (n+1) :=
    fun s _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using s.card_le_univ))
  rw [← Finset.sum_fiberwise_of_maps_to he]
  apply Finset.sum_congr rfl
  intro j _
  rw [entry,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]

end Arcs

end MatrixComplexity.LimitedRandomness
