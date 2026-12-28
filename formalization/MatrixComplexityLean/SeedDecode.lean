import MatrixComplexityLean.SeedNodes

/-! # Any sufficiently large subset of seeds determines the encoded coefficients -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Construction
variable [RCLike F] {R : Rules F} {P Q B C : Bank F I} {f g : Signal F I}
  {out : (I → F) → Bill} {u₁ u₂ v₁ v₂ : ℕ}


variable [Fintype A] (N : Nodes A)

theorem Nodes.decode (w : A → Fin k → ℕ)
    (hw : ∀ i j, (w i j : ZMod N.prime) = N.node i ^ (j:ℕ)) (v : Fin k → F)
    {s : Finset A} (hs : k ≤ s.card)
    (h : ∀ i ∈ s, ∑ j, (w i j:F)*v j=0) : v=0 := by
  obtain ⟨t,ht,hk⟩ := Finset.exists_subset_card_eq hs
  let e : t ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using hk)
  let row (i : Fin k) := (e.symm i).val
  have hi : Function.Injective row := fun x y h => e.symm.injective (Subtype.ext h)
  apply Matrix.mulVec_injective_of_det_ne_zero (N.independent (F:=F) row hi w hw)
  rw [Matrix.mulVec_zero]
  exact funext fun i => h _ (ht (e.symm i).2)

theorem Nodes.recover [Fintype J] (key : J ≃ Fin k) (w : A → J → ℕ)
    (hw : ∀ i j, (w i j : ZMod N.prime) = N.node i ^ (key j).val) (v : J → F)
    {s : Finset A} (hs : k ≤ s.card)
    (h : ∀ i ∈ s, ∑ j, (w i j:F)*v j=0) : v=0 := by
  have hz := N.decode (fun i => w i ∘ key.symm) (by intro i j; simp [hw]) (v ∘ key.symm) hs
    (fun i hi => (key.symm.sum_comp (fun j => (w i j:F)*v j)).trans (h i hi))
  exact funext fun i => by simpa using congrFun hz (key i)

def Nodes.left (i : A) (r : Fin a) := N.power i (r:ℕ)
def Nodes.right (a : ℕ) (i : A) (r : Fin b) := N.power i (a*(r:ℕ))

theorem Nodes.blocks (v : Fin a × Fin b → F)
    {s : Finset A} (hs : a*b ≤ s.card)
    (h : ∀ i ∈ s, ∑ j : Fin a × Fin b,
      ((N.left i j.1:F)*(N.right a i j.2:F))*v j=0) : v=0 := by
  let key : Fin a × Fin b ≃ Fin (b*a) := (Equiv.prodComm _ _).trans finProdFinEquiv
  apply N.recover key (fun i j => N.left i j.1 * N.right a i j.2) _ v
    (s:=s) (by simpa [mul_comm b a] using hs)
  · simpa only [Nat.cast_mul] using h
  intro i j
  rw [left,right,Nat.cast_mul,residue,residue,← pow_add]
  rfl

end Construction

end Machines

end MatrixComplexity.LimitedRandomness
