import MatrixComplexityLean.SeedSliceFrame
import MatrixComplexityLean.SeedHidden

/-! # A coordinate plane transverse to any given real linear subspace -/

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

namespace Slice
open Link
local notation "ι" => RingHom.id ℝ

open Module Submodule

abbrev Subspace (I : Type) := Submodule ℝ (I → ℝ)
def codim (W : Subspace I) := finrank ℝ ((I → ℝ) ⧸ W)

theorem linear_size (W : A → Subspace I)
    (h : ∀ᶠ e in 𝓝 (0 : I → ℝ), (∀ i, e ∈ W i) → e = 0) :
    size I ≤ ∑ i, codim (W i) := by
  let t : (I → ℝ) →ₗ[ℝ] ((i : A) → (I → ℝ) ⧸ W i) :=
    LinearMap.pi fun i => (W i).mkQ
  have hi : Function.Injective t := by
    rw [injective_iff_map_eq_zero]
    intro e he
    have hp (i : A) : e ∈ W i := (Submodule.Quotient.mk_eq_zero _).mp (congrFun he i)
    obtain ⟨r,hr,hh,_⟩ := small_step h e
    rw [zero_add] at hh
    exact (smul_eq_zero.mp (hh (fun i => (W i).smul_mem r (hp i)))).resolve_left hr
  simpa [codim,size,Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hi

theorem transverse (W : Subspace I) (hn : n ≤ codim W) :
    ∃ B : Fin n → I → ℝ, Fixed B ∧ ∀ x, matrix B ι x ∈ W → x = 0 := by
  let v (i : I) := W.mkQ (basisV ℝ i)
  have hs : span ℝ (range v) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y,rfl⟩ := W.mkQ_surjective x
    have he : ∑ i, y i • basisV ℝ i = y := by ext; simp [Finset.sum_apply,basisV]
    rw [← he,map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact smul_mem _ _ (subset_span (mem_range_self (f:=v) i))
  obtain ⟨T,a,ha,ht,hi⟩ := exists_linearIndependent' ℝ v
  haveI := Finite.of_injective _ ha
  letI := Fintype.ofFinite T
  have hc := finrank_span_eq_card hi
  rw [ht,hs,finrank_top] at hc
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin n) (β:=T)
    (by rw [Fintype.card_fin,← hc]; exact hn)
  let B := fun j => basisV (I:=I) ℝ (a (g j))
  refine ⟨B,?_,?_⟩
  · intro j i K inst σ δ
    simp only [B,basisV]
    split <;> simp
  intro x hx
  have he : ∑ j, x j • B j = matrix B ι x := by
    ext i
    simp [matrix,Finset.sum_apply,mul_comm]
  rw [← he] at hx
  have hm : W.mkQ (∑ j, x j • B j) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
  simp only [map_sum,map_smul] at hm
  exact funext (Fintype.linearIndependent_iff.mp (hi.comp g g.injective) x hm)

end Slice

end MatrixComplexity.LimitedRandomness
