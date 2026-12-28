import MatrixComplexityLean.SeedNearGate

/-! # Real witnesses for the cut kernel evaluated along an infinitesimal arc -/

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

variable {L : Lens ℝ K}
open Straight
variable {T : Type} [Fintype T] (S : Straight ℝ I T m)
local notation "ι" => RingHom.id ℝ
variable {o : Extension realOps L} {x : I → ℝ} {z : I → K}

theorem up_row (L : Lens ℝ K) (r : Row ℝ I) (x : I → ℝ) :
    r.lin L.lift (up L x) = L.lift (r.lin ι x) := by
  change (∑ i, L.lift (r.wt i) * L.lift (x i)) = L.lift (∑ i, r.wt i * x i)
  rw [map_sum]
  simp

theorem quiet_up {A : Finset (Fin m)} {v : Reg I m → ℝ}
    (h : quiet S A v) : S.R L.lift (up L v)=0 := by
  funext i
  change (S.test i).lin L.lift (up L v) = 0
  rw [up_row,show (S.test i).lin ι v=0 from congrFun h.1 i,map_zero]

theorem quiet_gate {A : Finset (Fin m)} {v : Reg I m → ℝ}
    (h : quiet S A v) (hv : ∀ i ∈ A, v (.inr i)=0)
    (y : Reg I m → K) (i : Fin m) (hi : i ∈ A) :
    S.tangentRows L.lift y (up L v) i=0 := by
  obtain ⟨hl,hr⟩ := h.2 i hi
  cases hg : (S.gate i).op <;> simp only [tangentRows,LinearMap.coe_mk,AddHom.coe_mk,
    hg,Op.linear,up_row,hl,hr] <;> simp [up,hv _ hi]

theorem bounded_gate (o : Extension realOps L) (h : S.valid ι realOps x)
    (hz : ∀ i, L.Near (z i) (x i)) (v : Reg I m → ℝ) (i : Fin m) :
    L.Limited (S.tangentRows L.lift (S.run L.lift o.ops z) (up L v) i) := by
  have hy := run_near S o h hz
  have ha := (app_near (S.gate i).left hy).limited
  have hb := (app_near (S.gate i).right hy).limited
  have hc := (hy (.inr i)).limited
  have hx := (L.near_lift ((S.gate i).left.lin ι v)).limited
  have hw := (L.near_lift ((S.gate i).right.lin ι v)).limited
  have ht := (L.near_lift (v (.inr i))).limited
  cases hg : (S.gate i).op <;> simp only [tangentRows,LinearMap.coe_mk,AddHom.coe_mk,
    hg,Op.linear,up_row,sub_eq_add_neg]
  · exact ht.add ((hx.mul hb).add (ha.mul hw)).neg
  · exact ((ht.mul hb).add (hc.mul hw)).add hx.neg
  · exact ht.add (hc.mul hx).neg
  · exact (ha.mul ht).add hx.neg

end Singular

end MatrixComplexity.LimitedRandomness
