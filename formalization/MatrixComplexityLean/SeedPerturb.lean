import MatrixComplexityLean.SeedFamily

/-! # Analyticity and the differential of the potential on the linked disk -/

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

variable (u : XY p d q → ℝ) (y : DiskVars A p d q → ℝ)
local notation "ι" => RingHom.id ℝ

theorem analytic_input (i : A) : AnalyticAt ℝ (fun z => input ι u μ z i) y := by
  have hx (a : XY p d q) :
      AnalyticAt ℝ (fun z => point ι u μ z i a) y :=
    analyticAt_const.fun_add (analyticAt_const.fun_mul (analytic_proj (.inr (i,a)) y))
  apply analyticAt_pi_iff.mpr
  rintro (a|j)
  · exact hx a
  · exact (Finset.analyticAt_fun_sum Finset.univ (fun k =>
      fun _ => (hx (.inl (j.1,k))).fun_mul (hx (.inr (k,j.2))))).fun_add
      (analytic_proj (X:=DiskVars A p d q) (.inl j) y)

theorem input_line (a : DiskVars A p d q → ℝ) (i : A) :
    DVec (fun t : ℝ => input ι u μ (y+t • a) i) (tour ι u μ y i a) 0 := by
  have hx (k : XY p d q) :
      HasDerivAt (fun t : ℝ => point ι u μ (y+t • a) i k) (shift ι μ i a k) 0 :=
    ((line y a (.inr (i,k))).const_mul μ).const_add (u k)
  intro j
  cases j with
  | inl j =>
    change HasDerivAt _ (shift ι μ i a j+0) _
    rw [add_zero]
    exact hx j
  | inr j =>
    let P := point ι u μ y i
    let D := shift ι μ i a
    have ht (k : Fin d) :=
      (hx (.inl (j.1,k))).fun_mul (hx (.inr (k,j.2)))
    simp only [zero_smul,add_zero] at ht
    have he := (HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => ht k)).add (line y a (.inl j))
    have hswap : (∑ k, (D (.inl (j.1,k))*P (.inr (k,j.2)) + P (.inl (j.1,k))*D (.inr (k,j.2)))) =
        prod2 P D j := Finset.sum_congr rfl fun _ _ => add_comm _ _
    convert he using 1 <;> try rfl
    exact congrArg (· + a (.inl j)) hswap.symm

def ready (R : ℝ) := ∀ z ∈ disk (DiskVars A p d q) R,
  ∀ i, (S i).valid ι realOps (input ι u μ z i)

variable {u μ y} {R : ℝ} {S}
theorem ready.analytic (h : ready S μ u R) (hy : y ∈ disk (DiskVars A p d q) R) :
    AnalyticAt ℝ (total S ι realOps u μ) y := by
  unfold total
  apply Finset.analyticAt_fun_sum
  intro i _
  have he (j : Fin (N i)) := ((h y hy i).res real_smooth j).fun_comp (f:=fun z => input ι u μ z i) (analytic_input μ u y i)
  exact (Finset.analyticAt_fun_sum _ fun j _ => (he j).fun_mul (he j)).fun_div
    analyticAt_const two_ne_zero

theorem ready.line (h : ready S μ u R) (hy : y ∈ disk (DiskVars A p d q) R)
    (a : DiskVars A p d q → ℝ) :
    HasDerivAt (fun t : ℝ => total S ι realOps u μ (y+t • a)) (dp (field S ι realOps u μ y) a) 0 := by
  rw [pairing]
  have hd (i : A) := Straight.valid.pot_curve (S:=S i)
    (by simpa using h y hy i) real_smooth (input_line μ u y a i)
  simp only [zero_smul,add_zero] at hd
  exact HasDerivAt.fun_sum fun i _ => hd i

end Family

end MatrixComplexity.LimitedRandomness
