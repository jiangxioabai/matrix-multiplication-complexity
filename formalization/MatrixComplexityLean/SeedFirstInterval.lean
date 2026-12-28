import MatrixComplexityLean.SeedReveal

/-! # A fixed rank-one test below twice the inner dimension -/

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

namespace Singular

open Geometry

open Straight
local notation "ι" => RingHom.id ℝ
variable {T : Type} [Fintype T] {S : Straight ℝ (XYZ p d q) T m}
    {u : XY p d q → ℝ} {L : Lens ℝ K} {a : K}
open Arcs
variable {e : ℝ → Zed p q → ℝ} {v : Zed p q → K}
variable {U V : Set (XY p d q → ℝ)} {W : SpaceV (Zed p q)}


theorem CommonLine.bound (h : CommonLine S U) (hu : u ∈ U) : room S u 1 := by
  obtain ⟨W,⟨M,hm,_,hl⟩,he⟩ := h
  refine ⟨W,?_,he u hu⟩
  exact (Submodule.finrank_mono hl).trans_eq (finrank_span_singleton hm)

theorem CommonLine.fixed (h : CommonLine S U) :
    ∃ M, M ≠ 0 ∧ rankOne M ∧ ∀ x ∈ U, ∀ᶠ e in 𝓝 (0 : Zed p q → ℝ),
      dp M e = 0 → S.res ι realOps (translate x e) = 0 := by
  obtain ⟨W,⟨M,hm,hr,hl⟩,he⟩ := h
  refine ⟨M,hm,hr,fun x hx => ?_⟩
  filter_upwards [he x hx] with e he hz
  apply he
  intro w hw
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (hl hw)
  rw [dp_scalar,dp_comm,hz,mul_zero]

theorem first_interval (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) (hm : m ≤ 2*d)
    (ho : IsOpen U) (hne : U.Nonempty) (ha : ∀ x ∈ U, holds S x) :
    ∃ V, Inside U V ∧ (CommonLine S V ∨ (m = 2*d ∧ ∀ x ∈ V, room S x 2)) := by
  have hc : ∀ x ∈ U, holds (clean S) x := by
    simpa only [holds,clean_valid,clean_res] using ha
  obtain ⟨V,hv,he⟩ := normalized_interval hardy top (normalized_clean S) hp hd hq hm ho hne hc
  exact ⟨V,hv,by simpa only [CommonLine,room,invisible,clean_res] using he⟩

theorem budget_room (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) (hm : m ≤ 2*d)
    (ho : IsOpen U) (hne : U.Nonempty) (ha : ∀ x ∈ U, holds S x) :
    ∃ V, Inside U V ∧ ∀ x ∈ V, room S x (if m = 2*d then 2 else 1) := by
  obtain ⟨V,hv,he⟩ := first_interval hardy top hp hd hq hm ho hne ha
  refine ⟨V,hv,fun x hx => ?_⟩
  rcases he with he|⟨hm,h⟩
  · obtain ⟨W,hw,h⟩ := he.bound hx
    exact ⟨W,by split <;> omega,h⟩
  simpa [hm] using h x hx

end Singular

end MatrixComplexity.LimitedRandomness
