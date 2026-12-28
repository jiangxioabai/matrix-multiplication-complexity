import MatrixComplexityLean.TransformerCacheExponentialDensity
import Mathlib.Order.Filter.FilterProduct
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! # An algebraically independent point on a Zariski dense family -/

noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates.Tangent

open Filter

variable {X Y : Type}

/-- Every finite family of nonzero polynomial tests can be passed at one input. -/
theorem generic_filter {A : X → Y → ℝ} (hd : NoPolynomialRelation A) :
    ∃ U : Ultrafilter X, ∀ p : MvPolynomial Y ℝ, p ≠ 0 →
      ∀ᶠ x in U, MvPolynomial.eval (A x) p ≠ 0 := by
  classical
  let P := {p : MvPolynomial Y ℝ // p ≠ 0}
  have h (s : Finset P) : ∃ x, ∀ p ∈ s, MvPolynomial.eval (A x) p.val ≠ 0 := by
    obtain ⟨x,hx⟩ := not_forall.mp (mt (hd (∏ p ∈ s, p.val))
      (Finset.prod_ne_zero_iff.mpr fun p _ => p.property))
    rw [map_prod] at hx
    exact ⟨x,Finset.prod_ne_zero_iff.mp hx⟩
  choose x hx using h
  refine ⟨Ultrafilter.map x (Ultrafilter.of atTop),fun p hp => ?_⟩
  rw [Ultrafilter.coe_map,eventually_map]
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_ge_atTop ({⟨p,hp⟩} : Finset P)] with s hs
  exact hx s ⟨p,hp⟩ (hs (Finset.mem_singleton_self _))

abbrev FieldAt (U : Ultrafilter X) := Germ (U : Filter X) ℝ

def point (U : Ultrafilter X) : (X → ℝ) →+* FieldAt U :=
  Germ.coeRingHom _

def constants (U : Ultrafilter X) : Algebra ℝ (FieldAt U) :=
  ((point U).comp (Pi.constRingHom X ℝ)).toAlgebra

theorem represent (U : Ultrafilter X) (r : FieldAt U) : ∃ f, point U f = r :=
  Germ.inductionOn r fun f => ⟨f,rfl⟩

theorem equal (U : Ultrafilter X) (f : X → ℝ) (h : point U f = 0) :
    ∀ᶠ x in U, f x = 0 :=
  Germ.coe_eq.mp (show (f : Germ (U : Filter X) ℝ) = (↑(fun _ : X => (0:ℝ)) : Germ (U : Filter X) ℝ) from h)

theorem generic_coordinates {A : X → Y → ℝ} (U : Ultrafilter X)
    (h : ∀ p : MvPolynomial Y ℝ, p ≠ 0 → ∀ᶠ x in U, MvPolynomial.eval (A x) p ≠ 0) :
    letI := constants U
    AlgebraicIndependent ℝ (fun j => point U (fun x => A x j)) := by
  letI := constants U
  apply algebraicIndependent_iff.mpr
  intro p hp
  have he : MvPolynomial.aeval (fun j => point U (fun x => A x j)) p =
      point U (fun x => MvPolynomial.eval (A x) p) := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.aeval_C,MvPolynomial.eval_C]; rfl
    | add a b ha hb =>
      simp only [map_add,ha,hb]
      rw [← map_add]; rfl
    | mul_X a i ha =>
      simp only [map_mul,ha,MvPolynomial.aeval_X,MvPolynomial.eval_X]
      rw [← map_mul]; rfl
  by_contra hn
  obtain ⟨x,hx,hy⟩ := ((h p hn).and (equal U _ (he.symm.trans hp))).exists
  exact hx hy

end MatrixComplexity.TransformerCacheUpdates.Tangent
