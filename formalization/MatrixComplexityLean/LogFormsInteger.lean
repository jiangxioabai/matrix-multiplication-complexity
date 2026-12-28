import MatrixComplexityLean.LogFormsDependence
import MatrixComplexityLean.LogFormsConstants

/-! # A residue obstruction for logarithmic forms -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open IntermediateField

variable {R K I : Type} [Field R] [Field K] [Algebra R K] [IsAlgClosed K] [CharZero K]
    {s : Finset I} {j : I}

theorem integral_relation (M : Derivation R K K) (c y f : I → K) (hj : j ∈ s)
    (hm : M (y j) ≠ 0) (hc : ∀ i ∈ s, M (c i) = 0) (hy : ∀ i ∈ s, y i ≠ 0)
    (he : ∀ D : Derivation R K K, ∑ i ∈ s, c i * (D (y i) / y i - D (f i)) = 0) :
    ∃ m : I → ℤ, m j ≠ 0 ∧ ∑ i ∈ s, c i * (m i:K) = 0 := by
  classical
  let C := constants M
  obtain ⟨E,ht,halg⟩ := coordinate (moving hm)
  let b (i : I) : C := if h : i ∈ s then ⟨c i,hc i h⟩ else 0
  let a (i : I) := algebraMap C E (b i)
  have ha (i) (hi : i ∈ s) : algebraMap E K (a i) = c i := by
    show (b i : K) = c i
    simp [b,hi]
  let g := ∑ i ∈ s, c i * f i
  have eq (D : Derivation ℤ K K) (h : ∀ a, D (algebraMap E K a) = 0) :
      ∑ i ∈ s, algebraMap E K (a i) * (D (y i) / y i) = D g := by
    have hR (r : R) : D (algebraMap R K r) = 0 :=
      h (algebraMap C E (algebraMap R C r))
    have e : ∑ i ∈ s, c i * (D (y i) / y i - D (f i)) = 0 := he (over R D hR)
    simp only [mul_sub,Finset.sum_sub_distrib,sub_eq_zero] at e
    refine Eq.trans (Finset.sum_congr rfl fun i hi => congrArg (· * _) (ha i hi)) (e.trans ?_)
    unfold g
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hd : D (c i) = 0 := by rw [← ha i hi,h]
    rw [D.leibniz,hd,smul_zero,add_zero,smul_eq_mul]
  obtain ⟨m,hj',hr⟩ := descended a y g hj ht hy eq
  refine ⟨m,hj',?_⟩
  have e := congrArg (algebraMap E K) hr
  rw [map_sum,map_zero] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro i hi
  rw [map_mul,map_intCast,ha i hi]

end MatrixComplexity.Functional.LogForms
