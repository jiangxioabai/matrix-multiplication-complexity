import MatrixComplexityLean.LogFormsReal
import MatrixComplexityLean.RidgePuiseux

/-! # A generic rank obstruction for globally regular analytic circuits -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]


open MatrixProductVerification.ReverseCompiler

variable {B : Type} {r : ℕ} [Fintype X] [DecidableEq X] {U : Set (Data X)}

/-- A choice of coordinates and tangent directions that isolates a pole
in every selected support coordinate. The last clause is tested on the
actual scalar analytic function being computed. -/
def Detects (B : Type) (p : L → Fin r) (t : Cube I J L ℂ) (U : Set (Data X))
    (f : Scalar X) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [Algebra ℝ K] [Algebra ℂ K] (s : Series r B K),
    ∃ (y : X → K) (D : Frame I J L K),
      Dual y ∧ Leading s.M s.V D t p ∧
      (∀ x, s.Flat x → s.V.Frozen D x) ∧
      (∀ i, s.V.Plain D (y i)) ∧
      ∀ A : Chart U K, (∀ i, inputs A i = y i) → On U f → ∀ j, A.val f ∉ s.V.reg j

theorem circuit_obstruction [Fintype B] {p : L → Fin r} {t : Cube I J L ℂ} {f : Scalar X}
    {s : ℕ} (series : IteratedPuiseux)
    (ho : IsOpen U) (hu : IsPreconnected U) (hne : U.Nonempty)
    (hd : Detects B p t U f) (hc : EAC U (fun x (_ : Unit) => f x) s) :
    Border t (12*s) := by
  obtain ⟨x₀,hx⟩ := hne
  obtain ⟨c,hs,_,h⟩ := hc
  obtain ⟨Q,hQ⟩ := exists_source_of_standardRegularAt c.program x₀ (h x₀ hx).1
  have hr : Regular U Q := fun x hx => by rw [hQ]; exact (h x hx).1
  have he : EqOn (wire Q (c.port ())) f U := by
    intro x hx
    rw [wire,hQ]
    exact congrFun (h x hx).2 ()
  obtain ⟨E,hE,hE',A,hA⟩ := MatrixComplexity.Functional.LogForms.real_prescribe ho hu hx
  have hv : Variations A x₀ := by
    intro θ
    obtain ⟨d,hb,hc⟩ := hA θ
    exact ⟨d,ho,hx,hb,hc⟩
  obtain ⟨a,ha,_,hp⟩ := select (inputs A) (values A Q)
  obtain ⟨F,iF,hF,iR,iC,v,hv'⟩ := series E r B
  obtain ⟨y,D,hdual,hl,hf,hi,hpole⟩ := hd F v
  obtain ⟨σ,hσ,hfroz⟩ :=
    hv' X (inputs A) (inputs_independent ho hx A) a ha y hdual
  have hn : Chosen A σ v.V D Q := fun i h => hf _ (hfroz _ (hp i h))
  obtain ⟨S,hS,hc⟩ := register_dictionary ho hx hv hr hn (fun i => (hσ i).symm ▸ hi i)
  have han := analytic hr (c.port ())
  have hfa := AnalyticOnNhd.congr ho han he
  have hout := hc.1 (c.port ())
  rw [((liftChart A σ).eq_iff han hfa).mpr he] at hout
  apply (hl.output hout (hpole _ hσ hfa)).mono
  rw [hQ] at hS
  change c.program.arithmeticCount ≤ s at hs
  omega

end MatrixComplexity.RidgePrediction
