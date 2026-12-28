import MatrixComplexityLean.SeedPads

/-! # Product Hessians on disjoint sets of inner indices -/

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

variable [Fintype P] [Fintype D] [Fintype Q]

abbrev Raw (P D Q : Type) := (P×D)⊕(D×Q)

def slot (P Q : Type) (e : A ↪ D) : Raw P A Q ↪ Raw P D Q :=
  ⟨Sum.map (Prod.map id e) (Prod.map e id), by
    intro x y h
    cases x <;> cases y <;> simp [Prod.ext_iff] at * <;> grind⟩

def leftIn (P D Q : Type) : P×D ↪ Raw P D Q := ⟨Sum.inl,Sum.inl_injective⟩
def rightIn (P D Q : Type) : D×Q ↪ Raw P D Q := ⟨Sum.inr,Sum.inr_injective⟩

def prod2 (x y : Raw P D Q → K) (ij : P×Q) :=
  ∑ k, (x (.inl (ij.1,k)) * y (.inr (k,ij.2)) + y (.inl (ij.1,k)) * x (.inr (k,ij.2)))

theorem prod2_swap (x y : Raw P D Q → K) : prod2 x y = prod2 y x := by
  funext i
  exact Finset.sum_congr rfl fun _ _ => add_comm _ _

theorem prod2_pair (x : Mat K P D) (y : Mat K D Q) (ij : P×Q) :
    prod2 (pad (leftIn P D Q) x) (pad (rightIn P D Q) y) ij =
      ∑ k, x (ij.1,k) * y (k,ij.2) := by
  simp [prod2,pad,leftIn,rightIn]

theorem slot_apply (e : A ↪ D) (x : Raw P A Q) :
    slot P Q e x = Sum.map (Prod.map id e) (Prod.map e id) x := rfl

theorem other_inner {e : A ↪ D} {k : D} (hk : ∀ a, e a ≠ k)
    (x : Raw P A Q → K) (i : P) (j : Q) :
    pad (slot P Q e) x (.inl (i,k)) = 0 ∧ pad (slot P Q e) x (.inr (k,j)) = 0 := by
  constructor <;> apply pad_zero <;> intro a <;> cases a <;> simp [slot_apply,hk,Prod.ext_iff]

theorem disjoint_slots (e : A ↪ D) (f : B ↪ D) (h : ∀ i j, e i ≠ f j)
    (x : Raw P A Q → K) (y : Raw P B Q → K) :
    prod2 (pad (slot P Q e) x) (pad (slot P Q f) y) = 0 := by
  funext i
  apply Finset.sum_eq_zero
  intro k _
  by_cases he : ∃ a, e a = k
  · obtain ⟨a,rfl⟩ := he
    obtain ⟨h₁,h₂⟩ := other_inner (e:=f) (fun b => (h a b).symm) y i.1 i.2
    simp [h₁,h₂]
  · push Not at he
    obtain ⟨h₁,h₂⟩ := other_inner he x i.1 i.2
    simp [h₁,h₂]

theorem same_slots (e : A ↪ D) (x y : Raw P A Q → K) :
    prod2 (pad (slot P Q e) x) (pad (slot P Q e) y) = prod2 x y := by
  funext ij
  unfold prod2
  symm
  apply Fintype.sum_of_injective (fun a => e a) e.injective
  · intro k hk
    have he : ∀ i, e i ≠ k := fun i h => hk ⟨i,h⟩
    obtain ⟨h₁,h₂⟩ := other_inner he x ij.1 ij.2
    simp [h₁,h₂]
  · intro k
    have h1 (x : Raw P A Q → K) :
        pad (slot P Q e) x (.inl (ij.1,e k)) = x (.inl (ij.1,k)) :=
      pad_e (slot P Q e) x (.inl (ij.1,k))
    have h2 (x : Raw P A Q → K) :
        pad (slot P Q e) x (.inr (e k,ij.2)) = x (.inr (k,ij.2)) :=
      pad_e (slot P Q e) x (.inr (k,ij.2))
    simp [h1,h2]

theorem pad_comp (e : A ↪ B) (f : B ↪ C) (x : A → K) :
    pad (e.trans f) x = pad f (pad e x) := by
  funext i
  by_cases h : ∃ j, f j = i
  · obtain ⟨j,rfl⟩ := h
    rw [pad_e]
    simp [pad]
  · push Not at h
    rw [pad_zero h,pad_zero (fun i => h (e i))]

end MatrixComplexity.LimitedRandomness
