import MatrixComplexityLean.HigherModes
import MatrixComplexityLean.HigherKernelWork

/-! # Two orders of a weighted four-cycle -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


variable {j b l k : ℕ}

structure Four (n m j b : ℕ) where
  A : Fin m → Fin n → Fin m → ℝ
  B : Fin j → Fin b → Fin m → Fin m → ℝ
  C : Fin m → Fin m → Fin n → ℝ
  D : Fin j → Fin b → Fin n → Fin n → ℝ

namespace Four

def turn (F : Four n m j b) : Four n m j b :=
  ⟨fun i s p => F.C i p s, fun h v p r => F.B h v r p,
   fun i r t => F.A i t r, fun h v t s => F.D h v s t⟩

def cycle (F : Four n m j b) (v : Fin b) (a c : Row m j) :=
  ∑ z : Row n m, (∑ p, F.A a.1 z.1 p * F.B a.2 v p z.2) *
    (∑ t, F.C c.1 z.2 t * F.D c.2 v t z.1)

theorem cycle_full (F : Four n m j b) (v : Fin b) (a c : Row m j) :
    F.cycle v a c =
    ∑ z : Row n m, ∑ w : Row n m, F.A a.1 z.1 w.2 * F.B a.2 v w.2 z.2 *
      (F.C c.1 z.2 w.1 * F.D c.2 v w.1 z.1) := by
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_mul_sum,Fintype.sum_prod_type,Finset.sum_comm]

theorem cycle_turn (F : Four n m j b) (v : Fin b) (a c : Row m j) :
    F.turn.cycle v a c = F.cycle v (c.1,a.2) (a.1,c.2) := by
  rw [cycle_full,cycle_full,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro w _
  unfold turn
  dsimp
  ring

abbrev Coeff (l m j : ℕ) := Fin l → Fin m → Fin j → ℚ

def sweep (W : Coeff l m j)
    (A : Fin m → Fin n → Fin k → ℝ)
    (B : Fin j → Fin b → Fin k → Fin k → ℝ)
    (z : Row l n × Row b k) :=
  ∑ x : Row j k, (∑ i, (W z.1.1 i x.1:ℝ) * A i z.1.2 x.2) * B x.1 z.2.1 x.2 z.2.2

theorem sweep_eq (W : Coeff l m j)
    (A : Fin m → Fin n → Fin k → ℝ)
    (B : Fin j → Fin b → Fin k → Fin k → ℝ)
    (z : Row l n × Row b k) :
    sweep W A B z =
      ∑ a : Row m j, (W z.1.1 a.1 a.2:ℝ) *
        (∑ p, A a.1 z.1.2 p * B a.2 z.2.1 p z.2.2) := by
  unfold sweep
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum,mul_assoc]

def oriented (F : Four n m j b) (W T : Coeff l m j) :=
  ∑ z : Fin l × Fin b × Row n m, sweep W F.A F.B ((z.1,z.2.2.1),(z.2.1,z.2.2.2)) *
    sweep T F.C F.D ((z.1,z.2.2.2),(z.2.1,z.2.2.1))

theorem oriented_eq (F : Four n m j b) (W T : Coeff l m j) :
    F.oriented W T = ∑ u, ∑ v, ∑ a : Row m j, ∑ c : Row m j,
      (W u a.1 a.2:ℝ) * T u c.1 c.2 * F.cycle v a c := by
  unfold oriented
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  simp_rw [sweep_eq,Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [cycle,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

def value (F : Four n m j b) := ∑ v, ∑ a : Row m j, F.cycle v a a

theorem separation (F : Four n m j b) (S : Crossing m j l) :
    F.oriented S.A S.B + F.turn.oriented S.D S.C = F.value := by
  classical
  have hh (u : Fin l) (v : Fin b) :
      (∑ a : Row m j, ∑ c : Row m j,
        (S.D u a.1 a.2:ℝ) * S.C u c.1 c.2 * F.turn.cycle v a c) =
      ∑ a : Row m j, ∑ c : Row m j,
        (S.C u a.1 c.2:ℝ) * S.D u c.1 a.2 * F.cycle v a c := by
    let e : Row m j × Row m j ≃ Row m j × Row m j :=
      ⟨fun x => ((x.2.1,x.1.2),(x.1.1,x.2.2)),
       fun x => ((x.2.1,x.1.2),(x.1.1,x.2.2)),fun _ => rfl,fun _ => rfl⟩
    rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
    apply Fintype.sum_equiv e
    intro x
    dsimp only [e,Equiv.coe_fn_mk]
    rw [cycle_turn,mul_comm (S.D _ _ _:ℝ)]
  rw [oriented_eq,oriented_eq]
  simp_rw [hh]
  simp only [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  have hv (c : Row m j) :
      (∑ u, ((S.A u a.1 a.2:ℝ) * S.B u c.1 c.2 + (S.C u a.1 c.2:ℝ) * S.D u c.1 a.2)) =
        if a=c then 1 else 0 := by
    have he := congrArg (fun q : ℚ => (q:ℝ)) (S.spec a.1 c.1 a.2 c.2)
    by_cases he' : a.1=c.1 ∧ a.2=c.2 <;> simpa [Prod.ext_iff,he'] using he
  simp_rw [← add_mul,← Finset.sum_mul,hv]
  simp

end Four

end MatrixComplexity.TensorAttention
