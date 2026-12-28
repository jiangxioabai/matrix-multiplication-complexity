import MatrixComplexityLean.PrecisionKernel

/-!
# Bounded integral generators of a complex kernel

A maximal nonzero minor suffices for the coordinate bound used in the
separation argument. The resulting generators can be redundant.
-/

noncomputable section

namespace MatrixComplexity.AttentionPrecision.Hessian

def Siegel : Prop :=
  ∀ (U V : Type) [Fintype V] (B : U → V → ℕ) (A T : ℕ),
    1 ≤ A → 1 ≤ T → Fintype.card V ≤ A → (∀ i j, B i j ≤ T) → ∀ c : V → ℂ,
    (∀ i, ∑ j, c j * B i j = 0) →
    ∃ (r : ℕ) (b : Fin r → V → ℤ) (w : Fin r → ℂ),
      (∀ l j, |b l j| ≤ (↑(A*T) : ℤ)^A) ∧
      (∀ l i, ∑ j, (b l j : ℂ) * B i j = 0) ∧
      ∀ j, c j = ∑ l, w l * b l j

theorem kernel_generators : Siegel := by
  intro U V _ B A T hA hT hv h c hc
  classical
  obtain ⟨r,f,g,hd,hmax⟩ := Minors.maximal B
  let d := (Minors.sub B f g).det
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  let e := (Fintype.equivFin V).symm
  refine ⟨Fintype.card V,fun l k => (Minors.edge B f g (e l) k).det,fun l => c (e l) / d,
    fun l k => Minors.height B f g hA hT hv h _ _,?_,?_⟩
  · intro l i
    have hh := (Minors.right B f g i (e l)).trans (hmax i (e l))
    exact_mod_cast hh
  · intro k
    rw [e.sum_comp (fun j => c j / (d:ℂ) * (Minors.edge B f g j k).det)]
    simp_rw [div_mul_eq_mul_div]
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, Minors.left B f g c hc k,← div_eq_mul_inv]
    exact (mul_div_cancel_right₀ (c k) hd').symm

end MatrixComplexity.AttentionPrecision.Hessian
