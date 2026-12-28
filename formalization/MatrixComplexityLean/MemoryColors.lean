import MatrixComplexityLean.MemoryDegrees

/-! # Counting label collisions by finite averaging -/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention

open CircuitWork ArithmeticInputCode MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler
open Set

variable {n d q : ℕ}

open Finset
variable {h : ℕ} [NeZero h] {I K F : Type} [Fintype I] [DecidableEq I]
  [Fintype K] [DecidableEq K] [Fintype F]

/-- Translate just one label. Summing over all translations counts one
collision for each base assignment whenever the endpoints are distinct. -/
theorem label_sum (h : ℕ) [NeZero h] (i j : I) :
    h * (∑ a : I → Fin h, if a i = a j then 1 else 0) =
    Fintype.card (I → Fin h) * (if i = j then h else 1) := by
  by_cases hij : i = j
  · subst j
    simp [mul_comm]
  let c (a : I → Fin h) : ℕ := if a i = a j then 1 else 0
  let shift (z : Fin h) := Equiv.addRight (fun l : I => if l = i then z else 0)
  have he (a : I → Fin h) : (∑ z, c (shift z a)) = 1 := by
    have hw (z : Fin h) : c (shift z a) = if z = a j - a i then 1 else 0 := by
      simp [c,shift,Ne.symm hij,eq_sub_iff_add_eq,add_comm]
    simp [hw]
  rw [if_neg hij,mul_one]
  calc
    _ = ∑ _ : Fin h, ∑ a, c a := by simp [c]
    _ = ∑ z : Fin h, ∑ a, c (shift z a) := Finset.sum_congr rfl fun z _ =>
      (Equiv.sum_comp (shift z) c).symm
    _ = _ := by rw [Finset.sum_comm]; simp [he]

abbrev Labels (I K : Type) (h : ℕ) := (I → Fin h) × (K → Fin h)

def labelPair (p : F → I × K) (l : Labels I K h) (x : F) : Fin h × Fin h :=
  (l.1 (p x).1,l.2 (p x).2)

def charge (h : ℕ) (p : F → I × K) (x y : F) :=
  (if (p x).1 = (p y).1 then h else 1) * (if (p x).2 = (p y).2 then h else 1)

theorem pair_sum (h : ℕ) [NeZero h] (p : F → I × K) (x y : F) :
    h^2 * (∑ l : Labels I K h, if labelPair p l x = labelPair p l y then 1 else 0) =
      Fintype.card (Labels I K h) * charge h p x y := by
  have he : (∑ l : Labels I K h, if labelPair p l x = labelPair p l y then (1:ℕ) else 0) =
      (∑ a : I → Fin h, if a (p x).1 = a (p y).1 then 1 else 0) *
      (∑ b : K → Fin h, if b (p x).2 = b (p y).2 then 1 else 0) := by
    rw [Fintype.sum_prod_type,Fintype.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp [labelPair,Prod.ext_iff,ite_and] <;> split_ifs <;> rfl
  rw [he,pow_two,mul_mul_mul_comm,label_sum,label_sum]
  simp only [Labels,Fintype.card_prod,charge]
  ring

theorem charge_degree (h : ℕ) (p : F → I × K) (hp : Function.Injective p)
    (hc : Fintype.card F = h^2)
    (ha : ∀ i, deg (fun x => (p x).1) i ≤ 2*h)
    (hb : ∀ j, deg (fun x => (p x).2) j ≤ 2*h)
    (y : F) : ∑ x, charge h p x y ≤ 6*h^2 := by
  classical
  let a := fun x => (p x).1
  let b := fun x => (p x).2
  have he (x : F) : charge h p x y ≤ 1 +
      (if a x = a y then 1 else 0)*h + (if b x = b y then 1 else 0)*h +
      (if x = y then h^2 else 0) := by
    by_cases hx : x = y
    · subst x
      simp [charge,a,b,pow_two]
    have hn : ¬(a x = a y ∧ b x = b y) := fun h => hx (hp (Prod.ext h.1 h.2))
    unfold charge
    change (if a x = a y then h else 1) * (if b x = b y then h else 1) ≤ _
    split_ifs <;> simp_all <;> omega
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)).trans ?_
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,← deg_sum,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,mul_one,hc,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hl : deg a (a y) * h ≤ 2*h*h := Nat.mul_le_mul_right _ (ha _)
  have hr : deg b (b y) * h ≤ 2*h*h := Nat.mul_le_mul_right _ (hb _)
  nlinarith

end MatrixComplexity.MemoryRecomputationAttention
