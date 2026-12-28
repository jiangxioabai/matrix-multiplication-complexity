import MatrixComplexityLean.RidgeTasks
import MatrixComplexityLean.RidgeReductions

/-! # Tight inner products, prediction from weights and solve from inversion -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

open Matrix ArithmeticFormula

variable {n d s t : ℕ} {ext : Bool} {U : Set (Data X)} {V : Set (Data I)}
  {f : Data X → Data I} {g : Data I → Data J}

theorem dot_formula (a b : Fin n → X) :
    ∃ p : Formula X, p.operations ≤ 2*n-1 ∧
      ∀ x, p.value x = ∑ i, x (a i) * x (b i) := by
  induction n with
  | zero => exact ⟨.scalar 0,le_rfl,fun x => by simp [Formula.value]⟩
  | succ n ih =>
    cases n with
    | zero =>
      exact ⟨.binary .mul (.read (a 0)) (.read (b 0)),le_rfl,fun x => by
        simp [Formula.value,Operation.value]⟩
    | succ n =>
      obtain ⟨q,hq,h⟩ := ih (a ∘ Fin.succ) (b ∘ Fin.succ)
      refine ⟨.binary .add (.binary .mul (.read (a 0)) (.read (b 0))) q,?_,?_⟩
      · simp only [Formula.operations]; omega
      · intro x; rw [Fin.sum_univ_succ]
        simp only [Formula.value,Operation.value,h,Function.comp_apply]

theorem tight_dot [Fintype X] [Fintype I] (a b : I → Fin n → X) :
    DF (fun (x : Data X) j => ∑ i, x (a j i) * x (b j i)) (Fintype.card I * (2*n-1)) := by
  choose p hp h using fun j => dot_formula (a j) (b j)
  exact df_formula_bound p (fun x j => h j x) hp

theorem prediction_of_weights (hw : Gates ext univ (weights (n:=n) (d:=d)) s) :
    Gates ext univ (prediction (n:=n) (d:=d)) (s+(2*d-1)) := by
  have ht : DF (train (n:=n) (d:=d)) 0 := read true univ Sum.inl
  have h := (hw.after ht (U:=univ) (fun _ _ => trivial)).keep
  have hc := h.thenDF (tight_dot (fun (_ : Unit) (i : Fin d) => Sum.inl (.inr i))
    (fun _ i => Sum.inr i))
  rw [Fintype.card_unit,one_mul] at hc
  exact hc

theorem solve_of_inversion (hi : Gates ext (fullRank n) inversion s) :
    Gates ext (solveDomain n) solve (s+(2*n^2-n)) := by
  have h := (hi.after (read true univ (Sum.inl : IJ n n → ResponseIn n n))
    (U:=solveDomain n) (fun _ hx => hx)).keep
  have hc := h.thenDF (tight_dot (fun (i : Fin n) (j : Fin n) => Sum.inr (i,j))
    (fun _ j => Sum.inl (.inr j)))
  rw [Fintype.card_fin,Nat.mul_sub] at hc
  rw [show n*(2*n) = 2*n^2 by ring,Nat.mul_one] at hc
  exact hc

theorem fixed_reductions (series : IteratedPuiseux)
    (hnd : d ≤ n) (hd : 16 ≤ d)
    (hc : Gates ext univ (fixed (fixedRow hnd hd) (fixedCol hnd hd)) s) :
    Border (target (d/16) (n/4)) (18*s) ∧
      Border (target (d/16) (n/4)) (6*(n*d+3*s+1)) := by
  have h := rectangular_reduction series hnd hd hc.extended
  exact ⟨h.mono (by omega),h.mono (by omega)⟩

theorem all_reductions (series : IteratedPuiseux)
    (hnd : d ≤ n) (hd : 16 ≤ d)
    (hc : Gates ext univ (prediction (n:=n) (d:=d)) s) :
    Border (target (d/16) (n/4)) (18*s) ∧
      Border (target (d/16) (n/4)) (24*(s+1)) := by
  have h := rectangular_reduction series hnd hd (fixed_of_prediction _ _ hc).extended
  exact ⟨h.mono (by omega),h.mono (by omega)⟩

theorem square_reductions (series : IteratedPuiseux)
    (hn : 3 ≤ n) (hc :
      Gates ext univ (fixed (⟨0,by omega⟩ : Fin n) (⟨0,by omega⟩ : Fin n)) s ∨
      Gates ext (fullRank n) (firstSolve ⟨0,by omega⟩) s) :
    Border (target (n/3) (n/3)) (18*s) ∧
      Border (target (n/3) (n/3)) (24*(s+1)) := by
  have h : Border (target (n/3) (n/3)) (12*s) :=
    hc.elim (fun h => square_prediction series (⟨0,by omega⟩ : Fin n) h.extended)
      (fun h => square_inverse series (⟨0,by omega⟩ : Fin n) h.extended)
  exact ⟨h.mono (by omega),h.mono (by omega)⟩

end MatrixComplexity.RidgePrediction
