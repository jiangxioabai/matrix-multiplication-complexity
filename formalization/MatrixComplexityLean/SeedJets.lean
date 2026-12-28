import MatrixComplexityLean.SeedApply
import MatrixComplexityLean.SeedRows

/-! # Computing the energy data over the chosen stationary germ -/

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

variable [CharZero K] {C : Finset ℝ} {u : XY p d q → ℝ} {w : Zed p q → ℝ}
    (b : Coordinates realOps K (XY p d q) (Zed p q) C u w)
variable {S μ} {R : ℝ} {y : DiskVars A p d q → K}


structure Solution (S : Family A p d q M N) (μ : ℝ) (y : DiskVars A p d q → K) : Prop where
  valid : ∀ i, (S i).valid b.L.lift b.ext.ops (input b.L.lift (up b.L u) μ y i)
  tiny : Tiny b.L y
  gradient : field S b.L.lift b.ext.ops (up b.L u) μ y = b.t • push (up b.L w) y
  fixed : S.vars ⊆ C

def jets (h : Solution b S μ y) (i : A) : Energy K (XYZ p d q) :=
  ((S i).system _ _ _ (h.valid i)).energy
    ((S i).res b.L.lift b.ext.ops (input b.L.lift (up b.L u) μ y i)) b.t

variable {b}
namespace Solution
variable (h : Solution b S μ y)

theorem grad (i : A) :
    (jets b h i).g = b.t⁻¹ • slope S b.L.lift b.ext.ops (up b.L u) μ y i := by
  rw [slope,(S i).force_eq _ _ (h.valid i)]
  rfl

theorem common (j : Zed p q) : ∑ i, (jets b h i).g (.inr j) = up b.L w j := by
  simp only [h.grad,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,← Family.common,h.gradient]
  change b.t⁻¹ * (b.t * up b.L w j) = _
  rw [inv_mul_cancel_left₀ b.nonzero]

theorem along {δ : Motion K} (h0 : δ b.t = 0)
    (hc : Compatible b.ext.ops δ) (hf : ∀ a ∈ C, δ (b.L.lift a) = 0) (i : A) :
    Varies (jets b h i) δ (δ.vec (input b.L.lift (up b.L u) μ y i)) :=
  (Straight.along (h.valid i) (fixed_path b h.fixed hf i) hc).varies b.nonzero h0

theorem along_u (i : A) (a : XY p d q → K) :
    Varies (jets b h i) (Motion.combine b.U a)
      ((Motion.combine b.U a).vec (input b.L.lift (up b.L u) μ y i)) := by
  apply h.along _ (Compatible.combine b.compatible.2.1 a)
  · intro c hc
    rw [Motion.combine_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [(b.constants c hc).1 j,mul_zero]
  · simp [Motion.combine_apply,b.frozen.1]

theorem along_w (i : A) (j : Zed p q) :
    Varies (jets b h i) (b.W j) ((b.W j).vec (input b.L.lift (up b.L u) μ y i)) :=
  h.along (b.frozen.2 j) (b.compatible.2.2 j) (fun a ha => (b.constants a ha).2 j) i

theorem third (i : A) : Terms (jets b h i).T (4*M i) := by
  simpa [size,jets] using ((S i).system _ _ _ (h.valid i)).energy_terms
    ((S i).res b.L.lift b.ext.ops (input b.L.lift (up b.L u) μ y i)) b.t

theorem bound (hd : 0 < d)
    (hh : ∀ᶠ z in 𝓝 u, ∀ i, (S i).res (RingHom.id ℝ) realOps (graphPoint z) = 0)
    (i : A) : linearSize (jets b h i).H ≤ 3*M i := by
  have he := (S i).rows_bound b.ext hd (hh.mono fun z hz => hz i)
  simpa [size,jets] using ((S i).system _ _ _ (h.valid i)).energy_bound
    ((S i).res b.L.lift b.ext.ops (input b.L.lift (up b.L u) μ y i)) b.t he

end Solution

end Family

end MatrixComplexity.LimitedRandomness
