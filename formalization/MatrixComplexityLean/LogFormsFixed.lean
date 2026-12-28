import MatrixComplexityLean.LogFormsField

/-! # Removing ordinary coordinate directions while preserving logarithmic defects -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open Set Filter
open scoped Topology Classical
variable {X : Type} [Fintype X] {U : Set (X → ℝ)} {x₀ : X → ℝ} {f g : Scalar X}
variable {K : Type} [Field K] [Algebra ℝ K] {A : Chart U K}

theorem sum_apply {I : Type} (s : Finset I) (d : I → Derivation ℝ K K) (x : K) :
    (∑ i ∈ s, d i) x = ∑ i ∈ s, d i x :=
  DFunLike.congr_fun (Derivation.coe_sum_linearMap s d) x |>.trans (LinearMap.sum_apply ..)

theorem RegularChart.cancel (h : RegularChart A x₀) (hx : x₀ ∈ U) (D : Derivation ℝ K K) :
    ∃ E : Derivation ℝ K K, (∀ i, E (A.val (fun x => x i)) = 0) ∧
      ∀ f, On U f → A.defect E f = A.defect D f := by
  let e (i : X) (j : X) : ℝ := if i = j then 1 else 0
  choose L hl hL using fun i => h.derivative (e i)
  let a (i : X) := D (A.val (fun x => x i))
  let M := ∑ i, a i • L i
  have hr : Compatible A M := by
    intro f hf
    unfold M
    simp only [sum_apply,Derivation.coe_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hl i _ hf]; ring
  refine ⟨D - M,?_,?_⟩
  · intro i
    change a i - (∑ j, a j • L j) (A.val (fun x => x i)) = 0
    simp only [sum_apply,Derivation.coe_smul,Pi.smul_apply,smul_eq_mul,hL,e]
    simp
  intro f hf
  have hn := A.ne (on_exp hf) (fun x _ => (Real.exp_pos _).ne') ⟨_,hx⟩
  simp only [Chart.defect,Derivation.coe_sub,Pi.sub_apply,hr _ hf,sub_div]
  field_simp
  ring

end MatrixComplexity.Functional.LogForms
