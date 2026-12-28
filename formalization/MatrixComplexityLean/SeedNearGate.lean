import MatrixComplexityLean.SeedNearRate

/-! # Nonvanishing of the gate factors and convergence of their two rows -/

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

theorem factor_regular {g : Op} {a b c : ℝ} (hv : g.valid realOps a b)
    (hc : c = g.act realOps a b) : g.factor a c ≠ 0 := by
  cases g
  · simp [Op.factor]
  · simp [Op.factor]
  · simp [Op.factor,hc,Op.act,realOps,Real.exp_ne_zero]
  exact div_ne_zero hv.2.2.2 two_ne_zero

theorem factor_near (g : Op) {a c : ℝ} {x y : K} (ha : L.Near x a)
    (hc : L.Near y c) : L.Near (g.factor x y) (g.factor a c) := by
  have h2 : L.Near 2 2 := by simpa only [one_add_one_eq_two] using L.near_one.add L.near_one
  cases g
  · exact L.near_one.neg
  · exact L.near_one
  · exact quotient_near hc.neg h2 two_ne_zero
  · exact quotient_near ha h2 two_ne_zero

theorem regular_coeff (o : Extension realOps L)
    (h : S.valid ι realOps x) (hz : ∀ i, L.Near (z i) (x i))
    (i : Fin m) : ∃ a ≠ 0, L.Near (S.coeff L.lift (S.run L.lift o.ops z) i) a := by
  have he := run_near S o h hz
  exact ⟨_,factor_regular (h i) (S.out _ _ _ i),factor_near _ (app_near _ he) (he _)⟩

theorem regular_rows (o : Extension realOps L) (h : S.valid ι realOps x)
    (hz : ∀ i, L.Near (z i) (x i)) {v : I → K} {a : I → ℝ}
    (hv : ∀ i, L.Near (v i) (a i)) (i) :
    L.Near (S.firstRows L.lift (S.forward L.lift o.ops z v) i)
      (S.firstRows ι (S.forward ι realOps x a) i) ∧
    L.Near (S.secondRows L.lift (S.forward L.lift o.ops z v) i)
      (S.secondRows ι (S.forward ι realOps x a) i) := by
  have he := forward_near S o h hz hv
  have hl := row_near (S.gate i).left (fun j _ => he j)
  have hr := row_near (S.gate i).right (fun j _ => he j)
  cases hg : (S.gate i).op <;> simp only [firstRows,secondRows,LinearMap.coe_mk,AddHom.coe_mk,
    hg,Op.fst,Op.snd] <;> constructor <;> first | exact hl | exact hr | exact he _

end Singular

end MatrixComplexity.LimitedRandomness
