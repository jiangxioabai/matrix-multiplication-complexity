import MatrixComplexityLean.SeedPriceMoment
import MatrixComplexityLean.SeedPriceProbe

/-! # A simultaneous list selected using a finite union bound -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Accounting
open Deck Geometry
variable [Fintype A] [Fintype X] [Fintype I] [Fintype J]
  {R : ℝ} {W V : SpaceV I} {D : X → I → ℝ} {s : Finset A}

def remaining (D : X → I → ℝ) (f : A → X) (s : Finset A) : SpaceV I where
  carrier := {v | ∀ i ∈ s, dp (D (f i)) v = 0}
  zero_mem' := fun _ _ => dp_nil _
  add_mem' := by
    intro v w hv hw i hi
    rw [dp_plus,hv i hi,hw i hi,add_zero]
  smul_mem' := by
    intro a v hv i hi
    rw [dp_scalar,hv i hi,mul_zero]

theorem remain_insert (D : X → I → ℝ) (f : A → X) (x : X) {i : A} (hi : i ∉ s) :
    remaining D (Function.update f i x) (insert i s) = cutBy (remaining D f s) (D x) := by
  ext v
  change (∀ j ∈ insert i s, dp (D (Function.update f i x j)) v = 0) ↔
    (∀ j ∈ s, dp (D (f j)) v = 0) ∧ dp (D x) v = 0
  constructor
  · intro h
    constructor
    · intro j hj
      have hj' := h j (Finset.mem_insert_of_mem hj)
      simpa [show j≠i from fun e => hi (e ▸ hj)] using hj'
    simpa using h i (Finset.mem_insert_self _ _)
  rintro ⟨h,he⟩ j hj
  rcases Finset.mem_insert.mp hj with rfl|hj
  · simpa using he
  simpa [show j≠i from fun e => hi (e ▸ hj)] using h j hj

theorem list_bound [Nonempty X] (hr : 1 ≤ R) (h : Tests D R) (s : Finset A) :
    avg (fun f : A → X => potential R (remaining D f s)) ≤ (2/R)^s.card*R^size I := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,pow_zero,one_mul]
    conv_rhs => rw [← constant (A:=A → X) (R^size I)]
    exact compare fun _ => potential_bound hr _
  | @insert i s hi ih =>
    rw [resample i]
    simp_rw [remain_insert _ _ _ hi]
    apply (compare fun f => contract hr h (remaining D f s)).trans
    rw [avg_scale,Finset.card_insert_of_notMem hi,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by positivity)

def Separates (D : X → I → ℝ) (f : A → X) (k : ℕ) :=
  ∀ v : I → ℝ, v ≠ 0 → (Finset.univ.filter fun i => dp (D (f i)) v=0).card < k

theorem good [Nonempty X] (hr : 1 ≤ R) (h : Tests D R)
    (hk : (Nat.choose (size A) k:ℝ)*((2/R)^k*R^size I) < 1) :
    ∃ f : A → X, Separates D f k := by
  let B := (Finset.univ : Finset A).powersetCard k
  let Z (f : A → X) := ∑ s ∈ B, potential R (remaining D f s)
  have hm : avg Z < 1 := by
    unfold Z
    rw [avg_total B (fun s f => potential R (remaining D f s))]
    have he : ∑ s ∈ B, avg (fun f : A → X => potential R (remaining D f s)) ≤
        ∑ _ ∈ B, ((2/R)^k*R^size I) := by
      apply Finset.sum_le_sum
      intro s hs
      simpa [(Finset.mem_powersetCard.mp hs).2] using list_bound hr h s
    apply he.trans_lt
    simpa [B,Finset.card_powersetCard,size] using hk
  obtain ⟨f,hf⟩ : ∃ f, Z f < 1 := by
    by_contra! hh
    exact hm.not_ge ((constant (A:=A → X) 1).symm.le.trans (compare hh))
  refine ⟨f,?_⟩
  intro v hv
  by_contra! he
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq he
  have ht : s ∈ B := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩
  have hh : remaining D f s ≠ ⊥ := by
    intro h₀
    have he : v ∈ remaining D f s := fun j hj => (Finset.mem_filter.mp (hs hj)).2
    rw [h₀] at he
    exact hv he
  apply hf.not_ge
  apply le_trans _ (Finset.single_le_sum (f:=fun s => potential R (remaining D f s))
    (fun _ _ => potential_nonneg hr _) ht)
  rw [potential,if_neg hh]
  exact one_le_pow₀ hr

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
