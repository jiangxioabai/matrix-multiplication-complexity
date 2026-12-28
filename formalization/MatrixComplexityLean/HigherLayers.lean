import MatrixComplexityLean.HigherBottom

/-! # Coalescing the second product against the first -/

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

/-- Coordinates of two layers in the free-linear-operation model.
Every linear form is given by its values on the standard basis. -/
structure Layers (A B C Z : Type) (r t : ℕ) where
  first : Fin r → A → ℝ
  second : Fin r → B → ℝ
  combine : Fin t → Fin r → ℝ
  third : Fin t → C → ℝ
  output : Fin t → Z → ℝ

def Layers.value (L : Layers A B C Z r t) (x : A) (y : B) (z : C) (w : Z) :=
  ∑ v, (∑ u, L.first u x * L.second u y * L.combine v u) * (L.third v z * L.output v w)

theorem coalesce [Fintype O] {P : A → B → O → ℝ} {Q : C → Z → O → ℝ}
    (D : CoefficientDecomposition P (Fin r)) (E : CoefficientDecomposition Q (Fin t)) :
    ∃ L : Layers A B C Z r t, ∀ x y z w, L.value x y z w = ∑ o, P x y o * Q z w o := by
  refine ⟨⟨D.left,D.right,fun v u => ∑ o, D.output u o * E.output v o,E.left,E.right⟩,?_⟩
  intro x y z w
  unfold Layers.value
  dsimp only
  simp_rw [D.computes,E.computes,Finset.sum_mul_sum,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun v u =>
    ∑ o, D.left u x * D.right u y * (D.output u o * E.output v o) *
      (E.left v z * E.right v w))]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  exact Finset.sum_congr rfl fun v _ => by ring

theorem cut (W T : Four.Coeff l m j)
    (P : A → Fin m → Fin n → Fin m → ℝ)
    (Q : B → Fin j → Fin b → Fin m → Fin m → ℝ)
    (R : C → Fin m → Fin m → Fin n → ℝ)
    (S : Z → Fin j → Fin b → Fin n → Fin n → ℝ) :
    ∃ L : Layers A B C Z (count n m l j b) (count m n l j b),
      ∀ x y z w, L.value x y z w = (Four.mk (P x) (Q y) (R z) (S w)).oriented W T := by
  obtain ⟨D⟩ := sweep_rank W P Q
    (fun z : Fin l × Fin b × Row n m => ((z.1,z.2.2.1),(z.2.1,z.2.2.2)))
  obtain ⟨E⟩ := sweep_rank T R S
    (fun z : Fin l × Fin b × Row n m => ((z.1,z.2.2.2),(z.2.1,z.2.2.1)))
  exact coalesce D E

abbrev Slice (n d r t : ℕ) := Layers (Row n d) (Row n d) (Row n d) (Triple n) r t

def Both (n d r t : ℕ) : Prop :=
  ∃ L M : Slice n d r t, ∀ x y z w,
    L.value x y z w + M.value z y x w = point x y z w

theorem crossed (W : Crossing m j l)
    (P : Row n d → Fin m → Fin n → Fin m → ℝ)
    (Q : Row n d → Fin j → Fin b → Fin m → Fin m → ℝ)
    (R : Row n d → Fin m → Fin m → Fin n → ℝ)
    (S : Triple n → Fin j → Fin b → Fin n → Fin n → ℝ)
    (h : ∀ x y z w, (Four.mk (P x) (Q y) (R z) (S w)).value = point x y z w) :
    Both n d (count n m l j b) (count m n l j b) := by
  obtain ⟨L,hL⟩ := cut W.A W.B P Q R S
  obtain ⟨M,hM⟩ := cut W.D W.C (fun z i t r => R z i r t) (fun y h v r p => Q y h v p r)
    (fun x i p s => P x i s p) (fun w h v s t => S w h v t s)
  refine ⟨L,M,fun x y z w => ?_⟩
  rw [hL,hM,← h]
  exact Four.separation _ W

end Mixed

end MatrixComplexity.TensorAttention
