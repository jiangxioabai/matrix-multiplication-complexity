import MatrixComplexityLean.SeedBorder

/-! # Tests of restricted products and coordinate measurements -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

abbrev Mat (F P D : Type) := P × D → F

variable [RCLike F] [Fintype P] [Fintype D] [Fintype Q]
def mulM (f : Mat F P D) (g : Mat F D Q) : Mat F P Q :=
  fun ij => ∑ k, f (ij.1,k)*g (k,ij.2)

def triple (f : Mat F P D) (g : Mat F D Q) (w : Mat F P Q) :=
  ∑ i, ∑ j, ∑ k, f (i,k)*g (k,j)*w (i,j)

theorem triple_eq (f : Mat F P D) (g : Mat F D Q) (w : Mat F P Q) :
    triple f g w = ∑ ij, mulM f g ij * w ij := by
  simp [triple,mulM,Fintype.sum_prod_type,Finset.sum_mul]

def unitV (F : Type) [RCLike F] (i : I) : I → F := fun j => if i=j then 1 else 0

@[simp] theorem unitV_at (i j : I) : unitV F i j = if i=j then 1 else 0 := rfl

theorem triple_unit (f : Mat F P D) (g : Mat F D Q) (w : P × Q) :
    triple f g (unitV F w) = ∑ k, f (w.1,k)*g (k,w.2) := by
  simp [triple_eq,mulM,mul_ite]

theorem triple_sum {I : Type} [Fintype I] (a : I → F) (f : I → Mat F P D)
    (g : Mat F D Q) (w : Mat F P Q) :
    triple (∑ i, a i • f i) g w = ∑ i, a i * triple (f i) g w := by
  simp only [triple,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum,
    mul_assoc]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem triple_sum' {I : Type} [Fintype I] (a : I → F) (g : I → Mat F D Q)
    (w : Mat F P Q) (f : Mat F P D) :
    triple f (∑ i, a i • g i) w = ∑ i, a i * triple f (g i) w := by
  simp only [triple,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum,
    mul_assoc]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem triple_sum'' {I : Type} [Fintype I] (a : I → F) (w : I → Mat F P Q)
    (f : Mat F P D) (g : Mat F D Q) :
    triple f g (∑ i, a i • w i) = ∑ i, a i * triple f g (w i) := by
  simp only [triple_eq,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def Bound (U : Set (Mat F P D)) (V : Set (Mat F D Q)) (W : Set (Mat F P Q)) (r : ℕ) :=
  BR (fun (f : U) (g : V) (w : W) => triple f.val g.val w.val) r

theorem Bound.test {U : Set (Mat F P D)} {V : Set (Mat F D Q)} {W : Set (Mat F P Q)}
    (ht : Bound U V W r) {f : X → Mat F P D} {g : Y → Mat F D Q} {w : Z → Mat F P Q}
    (hf : ∀ i, f i ∈ U) (hg : ∀ j, g j ∈ V) (hw : ∀ k, w k ∈ W) :
    BR (fun i j k => triple (f i) (g j) (w k)) r :=
  BR.pull ht (fun i => ⟨_,hf i⟩) (fun j => ⟨_,hg j⟩) (fun k => ⟨_,hw k⟩)

def Board (F D : Type) [RCLike F] [Fintype D] (E : Finset (P×Q)) (r : ℕ) :=
  BR (fun (f : Mat F P D) (g : Mat F D Q) (e : E) =>
    ∑ k, f (e.val.1,k)*g (k,e.val.2)) r

def Grid (F D : Type) [RCLike F] (E : Finset (P×Q)) :
    Tri F (P×D) (D×Q) E :=
  fun a b e => if (a.1,b.2)=e.val ∧ a.2=b.1 then 1 else 0

theorem Board.grid {E : Finset (P×Q)} (ht : Board F D E r) : BR (Grid F D E) r := by
  have h := BR.pull ht (unitV F) (unitV F) id
  rcases (show (fun (a : P×D) (b : D×Q) (e : E) =>
      ∑ k, unitV F a (e.val.1,k)*unitV F b (k,e.val.2)) = Grid F D E by
    funext a b e
    simp [Grid,Prod.ext_iff,ite_mul,mul_ite,ite_and,Finset.sum_ite_eq]
    <;> grind) with he
  exact he ▸ h

theorem board_of_grid {E : Finset (P×Q)} (ht : BR (Grid F D E) r) : Board F D E r := by
  have h := ((ht.mix (fun (_ : Mat F P D) i => i) id).cycle.mix
    (fun (_ : Mat F D Q) i => i) id).cycle.cycle
  unfold Board
  convert h using 1
  funext f g e
  simp [Fintype.sum_prod_type,Grid,Prod.ext_iff,mul_ite,ite_and]
  <;> exact Finset.sum_congr rfl fun _ _ => by ring

end MatrixComplexity.LimitedRandomness
