import MatrixComplexityLean.SeedCut
import MatrixComplexityLean.SeedCoefficient

/-! # Analyticity and definability of the reduced complex system -/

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

namespace Holomorphic

variable (o : Alphabet ℂ)
variable {T : Type} [Fintype T] (S : Straight ℂ (XYZ p d q) T m)
    (B : MapV ℂ I (Zed p q)) (P : MapV ℂ T I)
    (u : XY p d q → ℂ)
local notation "ι" => RingHom.id ℂ


/-- A regular holomorphic chart. Only the germ at the graph is required. -/
structure Chart : Prop where
  domain : ∀ᶠ z in 𝓝 (graphPoint u), S.valid ι o z
  analytic : AnalyticAt ℂ (S.res ι o) (graphPoint u)

theorem chart_of_smooth (hs : Smooth o) (h : S.valid ι o (graphPoint u)) : Chart o S u :=
  ⟨h.eventually hs,analyticAt_pi_iff.mpr fun i => h.res hs i⟩

def fibre (e : Zed p q → ℂ) := S.res ι o (translate u e)
def equation (z : I → ℂ) := P (fibre o S u (B z))

theorem translate_zero [Field F] (x : XY p d q → F) :
    translate x 0 = graphPoint x := by simp [translate,graphPoint]

theorem equation_expr : ExprVec o (fun v : Sample ℂ I => equation o S B P u v.2) := by
  apply ExprVec.applyMap P
  apply ExprVec.res S
  rintro (i|i)
  · exact Expr.const (u i)
  · have he : ExprVec o (fun v : Sample ℂ I => B v.2) :=
      ExprVec.applyMap B (f:=fun v => v.2) (fun j => Expr.var j)
    exact (Expr.const (prodVal u i)).add (he i)

theorem fibre_analytic (h : Chart o S u) :
    AnalyticAt ℂ (fibre o S u) 0 := by
  have he : AnalyticAt ℂ (fun e => translate u e) (0:Zed p q → ℂ) := by
    apply analyticAt_pi_iff.mpr
    rintro (i|i)
    · exact analyticAt_const
    · exact analyticAt_const.fun_add (analytic_proj i 0)
  have h' := h.analytic
  rw [← translate_zero] at h'
  exact h'.fun_comp (f:=translate u) he

theorem equation_analytic (h : Chart o S u) :
    AnalyticAt ℂ (fun z : (XY p d q → ℂ) × (I → ℂ) => equation o S B P z.1 z.2) (u,0) := by
  let L := fun z : (XY p d q → ℂ) × (I → ℂ) => translate z.1 (B z.2)
  have ha (i : XY p d q) : AnalyticAt ℂ
      (fun z : (XY p d q → ℂ) × (I → ℂ) => z.1 i) (u,0) :=
    (analytic_proj i u).fun_comp (f:=Prod.fst) (x:=(u,(0 : I → ℂ))) analyticAt_fst
  have hb : AnalyticAt ℂ L (u,0) := by
    apply analyticAt_pi_iff.mpr
    rintro (i|i)
    · exact ha i
    · have he : AnalyticAt ℂ (fun z : (XY p d q → ℂ) × (I → ℂ) => B z.2 i) (u,0) :=
        (by
          have hm : AnalyticAt ℂ (fun z : (XY p d q → ℂ) × (I → ℂ) => B z.2) (u,0) :=
            (map_analytic B 0).fun_comp (f:=Prod.snd) (x:=(u,(0 : I → ℂ))) analyticAt_snd
          exact analyticAt_pi_iff.mp hm i)
      exact (Finset.analyticAt_fun_sum _ fun k _ =>
        (ha (.inl (i.1,k))).fun_mul (ha (.inr (k,i.2)))).fun_add he
  have hv : AnalyticAt ℂ (S.res ι o) (L (u,0)) := by simpa [L,translate_zero] using h.analytic
  have hc : AnalyticAt ℂ (fun z => S.res ι o (L z)) (u,0) :=
    hv.fun_comp (f:=L) hb
  exact (map_analytic P _).fun_comp hc

end Holomorphic

end MatrixComplexity.LimitedRandomness
