import MatrixComplexityLean.SeedForms
import Mathlib.LinearAlgebra.Vandermonde

/-! # Simultaneous interpolation in rows of a measurement board -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

variable [RCLike F]

/-- A single tall matrix every square row minor of which is invertible. -/
theorem decoder (F Q : Type) [RCLike F] [Fintype Q] (v : ℕ) :
    ∃ W : Q → Fin v → F, ∀ e : Fin v ↪ Q, ∃ R : Fin v → Fin v → F, ∀ (x : Fin v → F) j,
      ∑ t, R j t * (∑ l, W (e t) l * x l) = x j := by
  let f : Q → F := fun i => ((Fintype.equivFin Q i).val : F)
  have hf : Function.Injective f :=
    Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin Q).injective)
  refine ⟨fun i l => f i ^ l.val,fun e => ?_⟩
  let V := Matrix.vandermonde (f ∘ e)
  have hv := Matrix.det_vandermonde_ne_zero_iff.mpr (hf.comp e.injective)
  refine ⟨fun i j => V⁻¹ i j, fun x j => ?_⟩
  have he : V⁻¹ *ᵥ (V *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hv),Matrix.one_mulVec]
  simpa [Matrix.mulVec,dotProduct,Matrix.vandermonde_apply,V] using congrFun he j

variable [Fintype P] [Fintype D] [Fintype Q]

def Full (F P D Q : Type) [RCLike F] [Fintype D] (r : ℕ) :=
  BR (fun (f : Mat F P D) (g : Mat F D Q) (e : P×Q) =>
    ∑ k, f (e.1,k)*g (k,e.2)) r

theorem Board.rect {E : Finset (P×Q)} (ht : Board F D E r) (rows : Fin u ↪ P)
    (cols : Fin u → Fin v ↪ Q) (good : ∀ i t, (rows i,cols i t) ∈ E) :
    Full F (Fin u) D (Fin v) r := by
  obtain ⟨W,hW⟩ := decoder F Q v
  choose R hR using fun i => hW (cols i)
  let L (x : Mat F (Fin u) D) : Mat F P D :=
    fun a => Function.extend rows (fun i => x (i,a.2)) 0 a.1
  let Y (y : Mat F D (Fin v)) : Mat F D Q :=
    fun b => ∑ t, W b.2 t * y (b.1,t)
  let out (e : Fin u × Fin v) (t : Fin v) : E := ⟨_,good e.1 t⟩
  have h := ((((BR.pull ht L Y id).cycle.cycle).mix out (fun e => R e.1 e.2))).cycle
  unfold Full
  convert h using 1
  funext x y e
  simp only [out,L,Y,id_eq,Function.Injective.extend_apply rows.injective,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α:=Fin v))]
  apply Finset.sum_congr rfl
  intro k _
  have he := hR e.1 (fun i => y (k,i)) e.2
  rw [← he]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end MatrixComplexity.LimitedRandomness
