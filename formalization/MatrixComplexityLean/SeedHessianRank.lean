import MatrixComplexityLean.SeedThird

/-! # Dimension of the output gradient on an accepting path -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

abbrev linearSize {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) := Module.finrank K (LinearMap.range f)

theorem size_ker {V W U : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
    {f : V →ₗ[K] W} {g : V →ₗ[K] U} (h : ∀ x, f x = 0 → g x = 0) :
    linearSize g ≤ linearSize f := by
  have hh := Submodule.finrank_mono (show LinearMap.ker f ≤ LinearMap.ker g from
    fun x hx => h x hx)
  have h1 := f.finrank_range_add_finrank_ker
  have h2 := g.finrank_range_add_finrank_ker
  unfold linearSize
  omega

theorem size_comp (M : MapV K I J) (B : MapV K A I) :
    linearSize (M.comp B) ≤ linearSize M :=
  Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

theorem size_pair (M : MapV K I J) (N : MapV K I X) :
    linearSize (M.prod N) ≤ linearSize M + linearSize N := by
  let G := M.rangeRestrict.prod N.rangeRestrict
  have h : linearSize (M.prod N) ≤ linearSize G :=
    size_ker (fun x h => Prod.ext (congrArg Subtype.val (congrArg Prod.fst h))
      (congrArg Subtype.val (congrArg Prod.snd h)))
  exact h.trans (by simpa only [Module.finrank_prod] using
    (LinearMap.range G).finrank_le)

namespace Implicit
variable {T : Type} [Fintype T] (S : Implicit K I X J T) (res : T → K)
theorem hess_bound (h : linearSize S.R ≤ size J) :
    linearSize (S.hess res) ≤ 3*size J := by
  let M := S.L.prod S.B
  let G := S.R.rangeRestrict.prod M
  have hf : linearSize (S.hess res) ≤ linearSize (G.comp S.U) := by
    apply size_ker
    intro a ha
    have h1 : S.R (S.U a) = 0 := congrArg Subtype.val (congrArg Prod.fst ha)
    have h2 : S.L (S.U a) = 0 := congrArg Prod.fst (congrArg Prod.snd ha)
    have h3 : S.B (S.U a) = 0 := congrArg Prod.snd (congrArg Prod.snd ha)
    apply ext_dp
    intro b
    rw [hess_spec,form,h1]
    have hc : S.second (S.U a) (S.U b) = 0 := by ext; simp [second,quadratic,h2,h3]
    simp [hc]
  have hb := (LinearMap.range (G.comp S.U)).finrank_le
  simp only [Module.finrank_prod,Module.finrank_pi] at hb
  apply hf.trans
  unfold linearSize size at *
  omega
end Implicit

end MatrixComplexity.LimitedRandomness
