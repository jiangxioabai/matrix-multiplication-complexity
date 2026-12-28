import MatrixComplexityLean.SeedDecode

/-! # Separate degrees in the auxiliary interpolation variables -/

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

def mon (d : I → ℕ) (x : I → ℝ) := ∏ i, x i ^ d i

inductive Degree (d : I → ℕ) : ((I → ℝ) → ℝ) → Prop
  | atom (a : I → ℕ) (h : a ≤ d) : Degree d (mon a)
  | plus {f g : (I → ℝ) → ℝ} (hf : Degree d f) (hg : Degree d g) : Degree d (fun x => f x + g x)
  | scale {f : (I → ℝ) → ℝ} (a : ℝ) (hf : Degree d f) : Degree d (fun x => a * f x)

namespace Degree

theorem mono (h : Degree d f) (he : d ≤ e) : Degree e f := by
  induction h with
  | atom a h => exact atom a (h.trans he)
  | plus _ _ a b => exact plus a b
  | scale a _ b => exact scale a b

theorem const (a : ℝ) : Degree d (fun _ => a) := by
  simpa [mon] using scale a (atom 0 (show (0 : I → ℕ) ≤ d from fun _ => Nat.zero_le _))

theorem sub (h : Degree d f) (h' : Degree d g) : Degree d (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using h.plus (h'.scale (-1))

theorem flip (h : Degree d f) (a : ℝ) : Degree d (fun x => f x * a) := by
  simp_rw [mul_comm _ a]; exact h.scale a

theorem multiply_mon (h : Degree d f) {a : I → ℕ} (ha : a ≤ e) :
    Degree (d+e) (fun x => f x * mon a x) := by
  induction h with
  | atom b hb =>
    rw [show (fun x => mon b x * mon a x) = mon (b+a) from
      funext fun x => by simp [mon,pow_add,Finset.prod_mul_distrib]]
    exact atom _ (add_le_add hb ha)
  | plus _ _ a b => simpa only [add_mul] using a.plus b
  | scale c _ h => simpa only [mul_assoc] using h.scale c

theorem mul (h : Degree d f) (h' : Degree e g) :
    Degree (d+e) (fun x => f x * g x) := by
  induction h' with
  | atom a ha => exact h.multiply_mon ha
  | plus _ _ a b => simpa only [mul_add] using a.plus b
  | scale c _ he => simpa only [mul_left_comm _ c] using he.scale c

theorem sum (s : Finset J) {u : J → (I → ℝ) → ℝ} (h : ∀ j, Degree d (u j)) :
    Degree d (fun x => ∑ j ∈ s, u j x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const (d:=d) 0)
  | @insert a s ha ih => simpa [ha] using (h a).plus ih

theorem prod (s : Finset J) {u : J → (I → ℝ) → ℝ} {v : J → I → ℕ}
    (h : ∀ j, Degree (v j) (u j)) :
    Degree (∑ j ∈ s, v j) (fun x => ∏ j ∈ s, u j x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const (d:=(0:I → ℕ)) 1)
  | @insert a s ha ih => simpa [ha] using (h a).mul ih

end Degree

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
