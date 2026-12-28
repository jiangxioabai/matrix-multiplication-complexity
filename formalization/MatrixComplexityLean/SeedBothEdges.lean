import MatrixComplexityLean.SeedReconstruct

/-! # One-sided measurements for a nonzero off-block direction -/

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

namespace Double

variable {L : MapV ℝ (XYZ p d q) I} {u : XY p d q → ℝ}
    {E : MapV ℝ (Fin 2) (Fin p)} {F : MapV ℝ (Fin 2) (Fin q)}
variable {v : I → ℝ}
local notation "M₁" => adj (window L)
local notation "P₁" => rowsP L u E
local notation "R₁" => colsR L u F
local notation "H₁" => lead L E F
local notation "δ₁" => moveBy L u E F

local notation "X₁" => edgeL L F
local notation "Y₁" => edgeR L E

def transposeFamily (H : (I → ℝ) →ₗ[ℝ] End2) : (I → ℝ) →ₗ[ℝ] End2 where
  toFun w := adj (H w)
  map_add' _ _ := by rw [map_add,adj_add]
  map_smul' _ _ := by rw [map_smul,adj_smul]; rfl

theorem Origin.limited (o : Origin L u E F v) (hd : 0 < d)
    (h : limitedPair P₁ R₁ H₁) : limitedPair P₁ R₁ M₁ := by
  let k : Fin d := ⟨0,hd⟩
  let A := (LinearMap.proj k).comp P₁
  let B := (LinearMap.proj k).comp R₁
  have hab (x y) : ∃ w, A w=x ∧ B w=y := by
    obtain ⟨w,hx,hy⟩ := o.indep (fun _ => x) (fun _ => y)
    exact ⟨w,congrFun hx k,congrFun hy k⟩
  have ha : Function.Surjective A := fun x => (hab x 0).imp fun _ e => e.1
  have hb : Function.Surjective B := fun y => (hab 0 y).imp fun _ e => e.2
  have hl (x) (hx : X₁ x v=0) (w) : dp (X₁ x w) (A w)=0 := (o.c_left x hx w k).1
  have hr (y) (hy : Y₁ y v=0) (w) : dp (Y₁ y w) (B w)=0 := (o.c_right y hy w k).1
  by_cases hx : ∃ x, X₁ x v=0 ∧ X₁ x ≠ 0
  · obtain ⟨x,hx,hn⟩ := hx
    refine ⟨tracePart H₁,0,Or.inl fun w hw ht _ => ?_⟩
    have hh : A w=0 := congrFun hw k
    apply o.kill hd w (skew_small A _ H₁ ha (hl x hx) hn (fun z => (o.c_left x hx z k).2) w hh ht)
    · exact fun z hz => skew_zero A _ ha (hl z hz) w hh
    intro y hy
    rw [skew_kills A B _ _ hab (hl x hx) hn (hr y hy) (fun z => (o.outer hd x hx y hy z).2)]
    rfl
  push Not at hx
  by_cases hy : ∃ y, Y₁ y v=0 ∧ Y₁ y ≠ 0
  · obtain ⟨y,hy,hn⟩ := hy
    let N := transposeFamily H₁
    refine ⟨tracePart N,0,Or.inr fun w hw ht _ => ?_⟩
    have hh : B w=0 := congrFun hw k
    have hp : adj (H₁ w)=0 := skew_small B _ N hb (hr y hy) hn
      (fun z => (o.c_right y hy z k).2) w hh ht
    have hz : H₁ w=0 := by
      apply LinearMap.ext; intro r; apply ext_dp; intro s
      rw [adj_spec,hp]; simp
    exact o.kill hd w hz (fun x he => by rw [hx x he]; rfl)
      (fun z he => skew_zero B _ hb (hr z he) w hh)
  push Not at hy
  have he (w) (hw : H₁ w=0) : M₁ w=0 :=
    o.kill hd w hw (fun x h => by rw [hx x h]; rfl) (fun y h => by rw [hy y h]; rfl)
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b,h.imp (fun e w hw h1 h2 => he _ (e _ hw h1 h2))
    (fun e w hw h1 h2 => he _ (e _ hw h1 h2))⟩

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
