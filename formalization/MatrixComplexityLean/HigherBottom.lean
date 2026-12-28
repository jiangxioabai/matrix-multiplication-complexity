import MatrixComplexityLean.HigherUniform

/-! # Bilinear generators of the two rectangular products -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}

open DeltaRule DeltaRule.RectangularRankPowerProgram AsymptoticCosts
namespace Mixed
variable {j b l k r t : ℕ} {A B C Z O : Type}

theorem arbitrary_rank (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] :
    Nonempty (CoefficientDecomposition
      (rectangularCoefficients (I:=I) (J:=J) (K:=K))
      (Fin (rectRank (Fintype.card I) (Fintype.card J) (Fintype.card K)))) := by
  let f := Fintype.equivFin I
  let g := Fintype.equivFin J
  let h := Fintype.equivFin K
  obtain ⟨D⟩ := rectRank_spec (Fintype.card I) (Fintype.card J) (Fintype.card K)
  refine ⟨fun t x => D.left t (f x.1,g x.2),fun t y => D.right t (g y.1,h y.2),
    fun t z => D.output t (f z.1,h z.2),?_⟩
  intro x y z
  rw [← D.computes]
  simp [rectangularCoefficients]

theorem generator (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
    (P : A → I × J → ℝ) (Q : B → J × K → ℝ) :
    Nonempty (CoefficientDecomposition
      (fun a b (z : I × K) => ∑ u, P a (z.1,u) * Q b (u,z.2))
      (Fin (rectRank (Fintype.card I) (Fintype.card J) (Fintype.card K)))) := by
  classical
  obtain ⟨D⟩ := arbitrary_rank I J K
  refine ⟨fun t a => ∑ x, P a x * D.left t x,fun t b => ∑ y, Q b y * D.right t y,D.output,?_⟩
  intro a b z
  have e : ∑ u, P a (z.1,u) * Q b (u,z.2) =
      ∑ x, ∑ y, P a x * Q b y * rectangularCoefficients x y z := by
    simp [rectangularCoefficients,Fintype.sum_prod_type,mul_ite,ite_and]
  rw [e]
  simp_rw [D.computes,Finset.sum_mul_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun t x =>
    ∑ y, P a x * D.left t x * (Q b y * D.right t y) * D.output t z)]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun t y =>
    P a x * D.left t x * (Q b y * D.right t y) * D.output t z)]
  apply Finset.sum_congr rfl
  intro y _
  exact Finset.sum_congr rfl fun t _ => by ring

def count (n k l j b : ℕ) := rectRank (l*n) (j*k) (b*k)

theorem sweep_rank (W : Four.Coeff l m j)
    (P : A → Fin m → Fin n → Fin k → ℝ)
    (Q : B → Fin j → Fin b → Fin k → Fin k → ℝ)
    (o : Z → Row l n × Row b k) :
    Nonempty (CoefficientDecomposition (fun x y z => Four.sweep W (P x) (Q y) (o z))
      (Fin (count n k l j b))) := by
  have h := generator (Row l n) (Row j k) (Row b k)
    (fun (a : A) z => ∑ i, (W z.1.1 i z.2.1 : ℝ) * P a i z.1.2 z.2.2)
    (fun (b : B) z => Q b z.1.1 z.2.1 z.1.2 z.2.2)
  rw [show rectRank (Fintype.card (Row l n)) (Fintype.card (Row j k)) (Fintype.card (Row b k)) =
    count n k l j b by simp [count]] at h
  obtain ⟨D⟩ := h
  exact ⟨D.left,D.right,fun t z => D.output t (o z),fun x y z => D.computes x y (o z)⟩

end Mixed

end MatrixComplexity.TensorAttention
