import MatrixComplexityLean.LogFormsEuler

/-! # Residues of logarithmic and exact differentials -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open Polynomial Differential

variable {E F : Type} [Field E] [Field F] [Algebra E F] {t x y : F} {a b : E}
variable [Differential F]

namespace Euler
variable (h : Euler E t)
include h

theorem split (hx : x ≠ 0) :
    ∃ n m : ℕ, ∃ (u : F) (a : E), Value t u a ∧ a ≠ 0 ∧ x = t^n / t^m * u := by
  obtain ⟨p,q,he⟩ := h.fraction x
  have hp : p ≠ 0 := by rintro rfl; simp [he] at hx
  have hq : q ≠ 0 := by rintro rfl; simp [he] at hx
  obtain ⟨n,r,hr,hr'⟩ := factor hp
  obtain ⟨m,s,hs,hs'⟩ := factor hq
  refine ⟨n,m,aeval t r / aeval t s,r.eval 0 / s.eval 0,?_,div_ne_zero hr' hs',?_⟩
  · simpa only [div_eq_mul_inv] using (Value.poly t r).mul
      ((Value.poly t s).inv h.trans hs')
  · rw [he,hr,hs,map_mul,map_mul,map_pow,map_pow,aeval_X,div_mul_div_comm]

theorem res (hx : x ≠ 0) : ∃ m : ℤ, Value t (logDeriv x) (m:E) := by
  obtain ⟨n,m,u,a,hu,ha,he⟩ := h.split hx
  have hn := pow_ne_zero n h.ne
  have hm := pow_ne_zero m h.ne
  refine ⟨(n:ℤ)-m,?_⟩
  rw [he,logDeriv_mul _ _ (div_ne_zero hn hm) (hu.nonzero h.trans ha),logDeriv_div _ _ hn hm,
    logDeriv_pow,logDeriv_pow,h.at_gen]
  simpa using (Value.const t ((n:E)-m)).add (h.unit hu ha)

theorem exact_zero [CharZero E] (v : Value t x′ a) : a = 0 := by
  by_cases hx : x = 0
  · rw [hx,map_zero] at v
    exact v.unique (Value.zero _) h.trans
  obtain ⟨n,m,u,b,hu,hb,he⟩ := h.split hx
  rcases le_or_gt m n with hmn | hmn
  · rw [div_eq_mul_inv,← pow_sub₀ _ h.ne hmn] at he
    rw [he] at v
    exact v.unique (h.regular (((Value.gen t).pow _).mul hu)) h.trans
  have hi : Value t x⁻¹ (0:E) := by
    rw [he,mul_inv_rev,inv_div,div_eq_mul_inv,← pow_sub₀ _ h.ne hmn.le]
    simpa [zero_pow (Nat.sub_pos_of_lt hmn).ne'] using
      (hu.inv h.trans hb).mul ((Value.gen t).pow (m-n))
  have hl : Value t (logDeriv x) (0:E) := by
    simpa [logDeriv,div_eq_mul_inv] using v.mul hi
  have hg : Value t (logDeriv x) ((n:E)-m) := by
    have hn := pow_ne_zero n h.ne
    have hm := pow_ne_zero m h.ne
    rw [he,logDeriv_mul _ _ (div_ne_zero hn hm) (hu.nonzero h.trans hb),logDeriv_div _ _ hn hm,
      logDeriv_pow,logDeriv_pow,h.at_gen]
    simpa using (Value.const t ((n:E)-m)).add (h.unit hu hb)
  exact (hmn.ne (Nat.cast_injective (sub_eq_zero.mp (hg.unique hl h.trans)))).elim

end Euler

end MatrixComplexity.Functional.LogForms
