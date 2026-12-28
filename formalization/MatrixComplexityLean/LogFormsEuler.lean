import MatrixComplexityLean.LogFormsAtZero

/-! # Euler differentiation at a transcendental parameter -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open Polynomial Differential

variable {E F : Type} [Field E] [Field F] [Algebra E F] {t x y : F} {a b : E}
variable [Differential F]

/-- A rational function field with the derivation t times d/dt. -/
structure Euler (E : Type) [Field E] {F : Type} [Field F] [Algebra E F] [Differential F]
    (t : F) : Prop where
  trans : Transcendental E t
  gen : t′ = t
  fixed : ∀ a, (algebraMap E F a)′ = 0
  fraction : ∀ x : F, ∃ p q : E[X], x = aeval t p / aeval t q

namespace Euler
variable (h : Euler E t)
include h

theorem ne : t ≠ 0 := by
  intro e
  exact X_ne_zero ((transcendental_iff_injective.mp h.trans)
    (show aeval t (X : E[X]) = aeval t (0 : E[X]) by rw [aeval_X,e,map_zero]))

theorem at_gen : logDeriv t = 1 := by rw [logDeriv,h.gen,div_self h.ne]

theorem poly (p : E[X]) : Value t (aeval t p)′ (0:E) := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C,h.fixed]; exact Value.zero t
  | add p q hp hq => rw [map_add,map_add]; simpa using hp.add hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,aeval_X,Derivation.leibniz,h.gen]
    simp only [smul_eq_mul]
    simpa only [mul_zero,zero_mul,zero_add] using ((Value.poly t (C a * X^n)).mul (Value.gen t)).add
      ((Value.gen t).mul ih)

theorem regular (u : Value t x a) : Value t x′ (0:E) := by
  obtain ⟨p,q,hq,hp,_⟩ := u
  have hq' := Value.poly t q
  rw [show x = aeval t p / aeval t q from (eq_div_iff (hq'.nonzero h.trans hq)).mpr hp,
    Derivation.leibniz_div]
  simp only [smul_eq_mul]
  simpa using ((hq'.inv h.trans hq).pow 2).mul
    ((hq'.mul (h.poly p)).sub ((Value.poly t p).mul (h.poly q)))

theorem unit (u : Value t x a) (ha : a ≠ 0) : Value t (logDeriv x) (0:E) := by
  simpa [logDeriv,div_eq_mul_inv] using (h.regular u).mul (u.inv h.trans ha)

end Euler

theorem factor {p : E[X]} (hp : p ≠ 0) :
    ∃ (n : ℕ) (u : E[X]), p = X^n*u ∧ u.eval 0 ≠ 0 := by
  obtain ⟨u,he,hu⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  exact ⟨p.rootMultiplicity 0,u,by simpa using he,fun hh => hu (dvd_iff_isRoot.mpr hh)⟩

end MatrixComplexity.Functional.LogForms
