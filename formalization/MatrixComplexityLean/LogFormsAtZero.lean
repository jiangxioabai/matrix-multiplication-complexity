import Mathlib.FieldTheory.Differential.Basic
import Mathlib.Tactic.Ring

/-! # The value of a rational function along a chosen transcendental coordinate -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open Polynomial Differential

variable {E F : Type} [Field E] [Field F] [Algebra E F] {t x y : F} {a b : E}

/-- A representation regular at zero with specified value. -/
def Value (t x : F) (a : E) := ∃ p q : E[X], q.eval 0 ≠ 0 ∧
    x * aeval t q = aeval t p ∧ a * q.eval 0 = p.eval 0

theorem Value.poly (t : F) (p : E[X]) : Value t (aeval t p) (p.eval 0) :=
  ⟨p,1,by simp,by simp,by simp⟩

theorem Value.const (t : F) (a : E) : Value t (algebraMap E F a) a := by
  simpa using poly t (C a)

theorem Value.zero (t : F) : Value t 0 (0:E) := by simpa using const t (0:E)

theorem Value.one (t : F) : Value t 1 (1:E) := by simpa using const t (1:E)

theorem Value.gen (t : F) : Value t t (0:E) := by simpa using poly t (X : E[X])

theorem Value.unique (u : Value t x a) (v : Value t x b) (ht : Transcendental E t) : a = b := by
  obtain ⟨p,q,hq,hp,ha⟩ := u
  obtain ⟨r,s,hs,hr,hb⟩ := v
  have h : p*s = r*q := by
    apply (transcendental_iff_injective.mp ht)
    simp only [map_mul,← hp,← hr]
    ring
  have e := congrArg (eval (0:E)) h
  simp only [eval_mul,← ha,← hb] at e
  apply mul_right_cancel₀ (mul_ne_zero hq hs)
  rw [← mul_assoc,e]
  ring

theorem Value.add (u : Value t x a) (v : Value t y b) : Value t (x+y) (a+b) := by
  obtain ⟨p,q,hq,hp,ha⟩ := u
  obtain ⟨r,s,hs,hr,hb⟩ := v
  refine ⟨p*s+r*q,q*s,by rw [eval_mul]; exact mul_ne_zero hq hs,?_,?_⟩
  · simp only [map_mul,map_add,← hp,← hr]
    ring
  · simp only [eval_mul,eval_add,← ha,← hb]
    ring

theorem Value.neg (u : Value t x a) : Value t (-x) (-a) := by
  obtain ⟨p,q,hq,hp,ha⟩ := u
  exact ⟨-p,q,hq,by simp [hp],by simp [ha]⟩

theorem Value.sub (u : Value t x a) (v : Value t y b) : Value t (x-y) (a-b) := by
  simpa [sub_eq_add_neg] using u.add v.neg

theorem Value.mul (u : Value t x a) (v : Value t y b) : Value t (x*y) (a*b) := by
  obtain ⟨p,q,hq,hp,ha⟩ := u
  obtain ⟨r,s,hs,hr,hb⟩ := v
  refine ⟨p*r,q*s,by rw [eval_mul]; exact mul_ne_zero hq hs,?_,?_⟩
  · simp only [map_mul,← hp,← hr]
    ring
  · simp only [eval_mul,← ha,← hb]
    ring

theorem Value.nonzero (u : Value t x a) (ht : Transcendental E t) (ha : a ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact ha (u.unique (Value.zero _) ht)

theorem Value.inv (u : Value t x a) (ht : Transcendental E t) (ha : a ≠ 0) :
    Value t x⁻¹ a⁻¹ := by
  have hx := u.nonzero ht ha
  obtain ⟨p,q,hq,hp,he⟩ := u
  exact ⟨q,p,by rw [← he]; exact mul_ne_zero ha hq,by rw [← hp,inv_mul_cancel_left₀ hx],
    by rw [← he,inv_mul_cancel_left₀ ha]⟩

theorem Value.pow (u : Value t x a) (n : ℕ) : Value t (x^n) (a^n) := by
  induction n with
  | zero => simpa using (Value.one (E:=E) t)
  | succ n ih => simpa only [pow_succ] using ih.mul u

theorem Value.sum {ι : Type} {s : Finset ι} {f : ι → F} {g : ι → E}
    (h : ∀ i ∈ s, Value t (f i) (g i)) :
    Value t (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Value.zero (E:=E) t
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end MatrixComplexity.Functional.LogForms
