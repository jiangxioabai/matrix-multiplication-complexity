import MatrixComplexityLean.SeedPlane

/-! # The relation between two active block projections -/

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

namespace Geometry

variable {U : Set (XY p d q → ℝ)}
variable {W H : SpaceV (Zed p q)} {S T : Finset (Fin d)} {k : Fin d}
  {u v : XY p d q → ℝ} {L : MapV ℝ (XYZ p d q) I}
variable {V : Set (XY p d q → ℝ)}
variable {M : Zed p q → ℝ} {i : Fin p} {j : Fin q}
    {a : Fin p → ℝ} {b : Fin q → ℝ}


theorem rankOne.switch (h : rankOne M) (a : Fin p → ℝ) (i : Fin p) (s j : Fin q) :
    M (i,j) * dp a (col s M) = M (i,s) * dp a (col j M) := by
  simp only [dp,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change M (i,j) * (a k * M (k,s)) = M (i,s) * (a k * M (k,j))
  linear_combination a k * h i k j s

theorem Study.active (study : Study L U u) (hm : M ∈ normals L u) (h0 : M (i,j) ≠ 0)
    (ha : a ∉ perp (cols (total L U))) : ¬ total L U ≤ killsL a j := by
  intro h
  obtain ⟨s,hs⟩ := spanL ha
  let B := {v : (XY p d q → ℝ) × (Zed p q → ℝ) | v.2 (i,j) = 0}
  have hc : IsClosed B := isClosed_eq (by fun_prop) continuous_const
  apply h0
  refine study.stable.extend_closed hs hc ?_ study.mem hm
  intro x hx N hn he
  have hj : dp a (col j N) = 0 := h (normal_total hx hn)
  have h1 : dp a (col s N) ≠ 0 := he
  have hz := (study.one _ hx _ hn).switch a i s j
  rw [hj,mul_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_right h1

theorem Study.factor (study : Study L U u) (ha : a ∈ perp (cols (normals L u)))
    (he : a ∉ perp (cols (total L U))) (hb : b ∈ perp (rows (normals L u))) :
    ∃ G : MapV ℝ (Fin d) (Fin d), ∀ x ∈ LinearMap.range (pull L u),
      G (atL a x) = atR b x := by
  obtain ⟨M,hm,i,j,h0⟩ := nonzero_matrix study.ne
  let E := LinearMap.range (pull L u)
  let P := (atL a).comp E.subtype
  have hp : Function.Surjective P := probeL study.stable study.one study.mem hm h0 he
  obtain ⟨F,hF⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  refine ⟨(atR b).comp (E.subtype.comp F),?_⟩
  intro x hx
  let y := (F (atL a x)).val
  have hy : atL a y = atL a x := LinearMap.congr_fun hF _
  have h : y-x ∈ foot (normals L u) d := (study.extraL ha he).2.2 _
    (E.sub_mem (F _).property hx) (by rw [map_sub,hy,sub_self])
  have hg : atR b (y-x) = 0 := vanishR hb h
  rw [map_sub] at hg
  exact sub_eq_zero.mp hg

theorem rankOne.proportional (h : rankOne M) {x : XY p d q → ℝ}
    {G : MapV ℝ (Fin d) (Fin d)} (hg : G (atL a (changeAt x M)) = atR b (changeAt x M))
    (he : M ∉ killsL a j) (i : Fin p) (k l : Fin d) :
    G (atR (row i M) x) k * atL (col j M) x l =
      G (atR (row i M) x) l * atL (col j M) x k := by
  have hp := congrArg G (h.left a x i j)
  rw [map_smul,map_smul,hg,h.right b x i j] at hp
  have ht := congrFun hp k
  have hl := congrFun hp l
  simp only [Pi.smul_apply,smul_eq_mul] at ht hl
  apply mul_left_cancel₀ (show dp a (col j M) ≠ 0 from he)
  linear_combination atL (col j M) x k * hl - atL (col j M) x l * ht

end Geometry

end MatrixComplexity.LimitedRandomness
