import MatrixComplexityLean.SeedPure

/-! # Directional derivatives in the infinitesimal calculation -/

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

structure Motion (K : Type) [Field K] extends K →+ K where
  rule : ∀ x y, toFun (x*y) = toFun x * y + x * toFun y

namespace Motion

instance : CoeFun (Motion K) (fun _ => K → K) := ⟨fun d => d.toAddMonoidHom⟩
variable (D : Motion K)

@[simp] theorem zero : D 0 = 0 := map_zero D.toAddMonoidHom
@[simp] theorem add (x y : K) : D (x+y) = D x + D y := map_add D.toAddMonoidHom x y
@[simp] theorem neg (x : K) : D (-x) = -D x := map_neg D.toAddMonoidHom _
@[simp] theorem sub (x y : K) : D (x-y) = D x - D y := map_sub D.toAddMonoidHom _ _
theorem mul (x y : K) : D (x*y) = D x * y + x * D y := D.rule x y
@[simp] theorem one : D 1 = 0 := by
  have h := D.mul 1 1
  simp only [one_mul,mul_one] at h
  exact add_left_cancel (show D 1+D 1=D 1+0 by rw [add_zero]; exact h.symm)

@[simp] theorem sum (f : I → K) (S : Finset I) :
    D (∑ i ∈ S, f i) = ∑ i ∈ S, D (f i) := map_sum D.toAddMonoidHom _ _

theorem quot {y : K} (x : K) (hy : y ≠ 0) (hd : D y = 0) :
    D (x/y) = D x / y := by
  have h := D.mul (x/y) y
  rw [div_mul_cancel₀ _ hy,hd,mul_zero,add_zero] at h
  exact (eq_div_iff hy).mpr h.symm

def vec (x : I → K) := fun i => D (x i)

@[simp] theorem vec_at (x : I → K) (i : I) : D.vec x i = D (x i) := rfl

@[simp] theorem vec_zero : D.vec (0 : I → K) = 0 := by ext; simp

@[simp] theorem vec_single (i : I) : D.vec (basisV K i) = 0 := by
  ext j
  simp [basisV,apply_ite (fun z => D z)]

@[simp] theorem vec_elim (a : I → K) (b : J → K) :
    D.vec (Sum.elim a b) = Sum.elim (D.vec a) (D.vec b) := by
  funext t; cases t <;> rfl

@[simp] theorem vec_add (x y : I → K) : D.vec (x+y) = D.vec x + D.vec y := by
  ext; simp

@[simp] theorem vec_sub (x y : I → K) : D.vec (x-y) = D.vec x - D.vec y := by
  ext; simp

theorem dot (x y : I → K) : D (dp x y) = dp (D.vec x) y + dp x (D.vec y) := by
  simp only [dp,vec,sum,mul,Finset.sum_add_distrib]

def combine (d : I → Motion K) (c : I → K) : Motion K where
  toFun x := ∑ i, c i * d i x
  map_zero' := by simp
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  rule x y := by
    simp only [mul,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem combine_apply (d : I → Motion K) (c : I → K) (x : K) :
    combine d c x = ∑ i, c i * d i x := rfl

end Motion

theorem dp_add (a b c : I → K) : dp (a+b) c = dp a c + dp b c := by
  simp [dp,add_mul,Finset.sum_add_distrib]

theorem dp_plus (a b c : I → K) : dp a (b+c) = dp a b + dp a c := by
  simp [dp,mul_add,Finset.sum_add_distrib]

theorem dp_diff (a b c : I → K) : dp a (b-c) = dp a b - dp a c := by
  simp [dp,mul_sub,Finset.sum_sub_distrib]

theorem dp_sub (a b c : I → K) : dp (a-b) c = dp a c - dp b c := by
  simp [dp,sub_mul,Finset.sum_sub_distrib]

@[simp] theorem dp_nil (a : I → K) : dp a 0 = 0 := by simp [dp]
@[simp] theorem nil_dp (a : I → K) : dp 0 a = 0 := by simp [dp]

theorem dp_scale (a b : I → K) (c : K) : dp (c • a) b = c * dp a b := by
  simp [dp,Finset.mul_sum,mul_assoc]

theorem dp_scalar (a b : I → K) (c : K) : dp a (c • b) = c * dp a b := by
  rw [dp_comm,dp_scale,dp_comm b]

theorem dp_split (a b : I → K) (c d : J → K) :
    dp (Sum.elim a c) (Sum.elim b d) = dp a b + dp c d := by
  simp [dp,Fintype.sum_sum_type]

end MatrixComplexity.LimitedRandomness
