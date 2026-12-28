import MatrixComplexityLean.SeedLift

/-! # Parameter derivatives of the sum of squared equality differences -/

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

open Link
namespace Family

variable {M N : A → ℕ} (S : Family A p d q M N)
variable (σ : ℝ →+* K) (o : Alphabet K) (u : XY p d q → K) (μ : ℝ) (y : DiskVars A p d q → K)

variable {σ o u μ y}

theorem move_input {δ : Motion K} (hu : δ.vec u = 0) (hμ : δ (σ μ) = 0) (i : A)
    (y : DiskVars A p d q → K) :
    δ.vec (input σ u μ y i) = tour σ u μ y i (δ.vec y) := by
  have he : δ.vec (point σ u μ y i) = shift σ μ i (δ.vec y) := by
    rw [point,Motion.vec_add,hu,zero_add]
    funext j
    change δ (σ μ * y (.inr (i,j))) = σ μ * δ (y (.inr (i,j)))
    rw [δ.mul,hμ,zero_mul,zero_add]
  rw [input,translated_diff,he]
  rfl

variable [CharZero K]

theorem differentiate {δ : Motion K} (hu : δ.vec u = 0) (hμ : δ (σ μ) = 0)
    (hf : ∀ i, (S i).Fixed σ δ) (hc : Compatible o δ)
    (h : ∀ i, (S i).valid σ o (input σ u μ y i)) :
    δ (total S σ o u μ y) = dp (field S σ o u μ y) (δ.vec y) := by
  rw [pairing,total,Motion.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := Straight.along (h i) (hf i) hc
  rw [half_diff,e.errors,move_input hu hμ,slope,(S i).force_eq _ _ (h i),
    Implicit.grad_spec]

variable {L : Lens ℝ K} (E : Extension realOps L)
    (u : XY p d q → ℝ) (μ : ℝ) (y : DiskVars A p d q → K)

include E in
theorem read_input (i : A) : ∀ᶠ r in puncture,
    down L r (input L.lift (up L u) μ y i) =
      input (RingHom.id ℝ) u μ (down L r y) i :=
  (eventually_all.mpr fun j => E.sim.input u μ (y:=fun t => down L t y) (z:=y)
    (fun _ => Eventually.of_forall fun _ => rfl) i j).mono fun _ h => funext h

theorem read_total : ∀ᶠ r in puncture,
    L.read r (total S L.lift E.ops (up L u) μ y) =
      total S (RingHom.id ℝ) realOps u μ (down L r y) :=
  E.sim.total S u μ (y:=fun t => down L t y) (z:=y)
    (fun _ => Eventually.of_forall fun _ => rfl)

theorem read_field : ∀ᶠ r in puncture,
    down L r (field S L.lift E.ops (up L u) μ y) =
      field S (RingHom.id ℝ) realOps u μ (down L r y) :=
  (eventually_all.mpr fun j => E.sim.field S u μ (y:=fun t => down L t y) (z:=y)
    (fun _ => Eventually.of_forall fun _ => rfl) j).mono fun _ h => funext h

end Family

end MatrixComplexity.LimitedRandomness
