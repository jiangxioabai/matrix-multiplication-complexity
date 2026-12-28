import MatrixComplexityLean.SeedThinDegree

/-! # Coefficient arrays indexed by a mixed-radix box -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Thin
open Construction
variable [Fintype I] {d e : I → ℕ} {f g : (I → ℝ) → ℝ}

abbrev Box (d : I → ℕ) (E : Fin n ≃ I) := ∀ j, Fin (d (E j)+1)

def value (E : Fin n ≃ I) (x : I → ℝ) (a : Box d E) :=
  ∏ i, x (E i) ^ (a i).val

theorem Degree.expand (h : Degree d f) (E : Fin n ≃ I) :
    ∃ c : Box d E → ℝ, ∀ x, f x = ∑ a, value E x a * c a := by
  induction h with
  | atom a ha =>
    let b : Box d E := fun i => ⟨a (E i),Nat.lt_succ_of_le (ha _)⟩
    refine ⟨fun j => if b=j then 1 else 0,fun x => ?_⟩
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    exact (E.prod_comp (fun i => x i ^ a i)).symm
  | plus _ _ h k =>
    obtain ⟨c,hc⟩ := h
    obtain ⟨b,hb⟩ := k
    exact ⟨fun j => c j + b j,fun x => by simp only [hc,hb,mul_add,Finset.sum_add_distrib]⟩
  | scale a _ h =>
    obtain ⟨c,hc⟩ := h
    exact ⟨fun j => a * c j,fun x => by simp only [hc,Finset.mul_sum,mul_left_comm a]⟩

def volume (d : I → ℕ) := ∏ i, (d i+1)

def place (d : I → ℕ) (E : Fin n ≃ I) (i : Fin n) :=
  ∏ j : Fin i.val, (d (E (Fin.castLE i.isLt.le j))+1)

def points [Fintype A] (d : I → ℕ) (E : Fin n ≃ I) (N : Nodes A) (s : A) (i : I) :=
  N.power s (place d E (E.symm i))

theorem point_mod [Fintype A] (E : Fin n ≃ I) (N : Nodes A) (s : A) (a : Box d E) :
    ((∏ i, points d E N s (E i) ^ (a i).val : ℕ) : ZMod N.prime) =
      N.node s ^ (finPiFinEquiv a).val := by
  rw [finPiFinEquiv_apply,Nat.cast_prod,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => by
    rw [Nat.cast_pow,points,Equiv.symm_apply_apply,N.residue,← pow_mul]
    rw [Nat.mul_comm]; rfl

end Thin

end Machines

namespace Machines
namespace Thin
open Construction
variable [Fintype I] [Fintype A] {d : I → ℕ} {f : (I → ℝ) → ℝ}

theorem Degree.interpolate (h : Degree d f) (N : Nodes A) (E : Fin n ≃ I)
    {s : Finset A} (hs : volume d ≤ s.card)
    (hv : ∀ i ∈ s, f (fun j => points d E N i j) = 0) : ∀ x, f x = 0 := by
  obtain ⟨c,hc⟩ := h.expand E
  have hb : ∏ i, (d (E i)+1) ≤ s.card :=
    (E.prod_comp (fun i => d i + 1)).le.trans hs
  have ht := N.recover finPiFinEquiv
    (fun i (a : Box d E) => ∏ j, points d E N i (E j) ^ (a j).val)
    (point_mod E N) c hb (fun i hi => by
      simpa only [value,Nat.cast_prod,Nat.cast_pow] using (hc _).symm.trans (hv i hi))
  intro x
  rw [hc,ht]
  simp

end Thin
end Machines

end MatrixComplexity.LimitedRandomness
