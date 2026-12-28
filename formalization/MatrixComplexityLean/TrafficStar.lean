import MatrixComplexityLean.TrafficPrices

/-! # Charging a core to three wires from the origin -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {r : Arms} {G c : ℕ} [Field K]

def star (K : Type) [Field K] (u v w : ℕ) :
    Array4 K (Fin u) (Fin v) (Fin w) (Fin u × Fin v × Fin w) :=
  fun i j k o => same K i o.1 * (same K j o.2.1 * same K k o.2.2)

theorem Price.star_value (φ : Price K r) (u v w : ℕ) :
    φ.val (star K u v w) =
    wireCost r u r.x * (wireCost r v r.y * wireCost r w r.z) := by
  let x : Array4 K (Fin u) Unit Unit (Fin u) := fun i _ _ o => same K i o
  let y : Array4 K Unit (Fin v) Unit (Fin v) := fun _ j _ o => same K j o
  let z : Array4 K Unit Unit (Fin w) (Fin w) := fun _ _ k o => same K k o
  let a : Fin u ≃ Fin u × Unit × Unit := ⟨fun i => (i,(),()),Prod.fst,fun _ => rfl,fun _ => rfl⟩
  let b : Fin v ≃ Unit × Fin v × Unit := ⟨fun j => ((),j,()),fun i => i.2.1,fun _ => rfl,fun _ => rfl⟩
  let c : Fin w ≃ Unit × Unit × Fin w := ⟨fun k => ((),(),k),fun i => i.2.2,fun _ => rfl,fun _ => rfl⟩
  exact (φ.reindex (product x (product y z)) a b c (Equiv.refl _)).trans (by
    rw [φ.prod,φ.prod];unfold x y z;rw [φ.ao,φ.bo,φ.xo])

theorem Price.core [Fintype I] [Fintype J] [Fintype X] (φ : Price K r)
    (f : I × J × X → K) (x : Fin u → I → K) (y : Fin v → J → K) (z : Fin w → X → K)
    (d : Fin u × Fin v × Fin w → K)
    (he : ∀ e, f e = ∑ l, d l*x l.1 e.1*y l.2.1 e.2.1*z l.2.2 e.2.2) :
    φ.val (plain f) ≤ wireCost r u r.x * (wireCost r v r.y * wireCost r w r.z) := by
  rw [← φ.star_value]
  refine le_trans (le_of_eq (congrArg φ.val ?_)) (φ.apply (star K u v w) x y z d)
  funext i j k _
  simp [transport,Fintype.sum_prod_type,plain,he,star,same,mul_ite,ite_mul]

theorem SumOfCores.price [Fintype I] [Fintype J] [Fintype X] (φ : Price K r)
    {f : I × J × X → K} (h : SumOfCores K a b c f p) :
    φ.val (plain f) ≤ p * (wireCost r a r.x * (wireCost r b r.y * wireCost r c r.z)) := by
  induction h with
  | zero => rw [show plain (0 : I × J × X → K) = 0 from rfl,φ.zero];simp
  | one x y z d hi hj hk he =>
    rw [Nat.cast_one,one_mul]
    exact (φ.core _ x y z d he).trans (mul_le_mul (wireCost_mono _ r.hx.le hi)
      (mul_le_mul (wireCost_mono _ r.hy.le hj) (wireCost_mono _ r.hz.le hk)
        (wireCost_nonneg _ _ _) (wireCost_nonneg _ _ _))
      (mul_nonneg (wireCost_nonneg _ _ _) (wireCost_nonneg _ _ _)) (wireCost_nonneg _ _ _))
  | add h g ih jh =>
    rw [Nat.cast_add,add_mul]
    exact (φ.subadd _ _).trans (add_le_add ih jh)

end MatrixComplexity.Communication
