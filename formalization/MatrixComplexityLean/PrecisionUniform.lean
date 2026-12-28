import MatrixComplexityLean.PrecisionCapture
import MatrixComplexityLean.PrecisionSeparation

/-! # Finitely many graph maps and analytic continuation on the full input space -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


open Hessian Oscillation
namespace Mixed


open RidgePrediction
variable {D : Set (Space m h)} {π : Pattern m h}

theorem finite_valid (S : ℕ) : {π : Pattern m h | valid S π}.Finite := by
  have he := Set.Finite.pi' (fun _ : Zone m h => Formula.finite (6*S) (8*S+1))
  apply ((Set.finite_Iic S).prod he).subset
  rintro ⟨p,f⟩ ⟨hp,l,G,hG,rfl⟩
  refine ⟨hp,fun i => ?_⟩
  have ⟨h1,h2⟩ := hG.small.out i
  change p ≤ S at hp
  change (G.out i).vars ≤ 6*S ∧ (G.out i).wt ≤ 8*S+1
  change _ ≤ 6*p at h1
  change _ ≤ 8*p+1 at h2
  omega

def target (y : Space m h) (i : Zone m h) := (block y i : ℂ)

theorem analytic_test (P : MvPolynomial (Zone m h) ℂ) (x : Space m h) :
    AnalyticAt ℝ (fun y => MvPolynomial.eval (target y) P) x := by
  have he (i : Zone m h) : AnalyticAt ℝ (fun y => target y i) x :=
    (Complex.ofRealCLM.analyticAt _).comp
      (analytic_mixed i.1.1 i.2.1.succ i.1.2.succ i.2.2.succ x)
  apply P.induction_on
  · intro c; simp only [MvPolynomial.eval_C]; exact analyticAt_const
  · intro a b ha hb
    simp only [map_add]
    exact ha.fun_add hb
  · intro a i ha
    simp only [map_mul,MvPolynomial.eval_X]
    exact ha.fun_mul (he i)

theorem extended (hu : (interior D).Nonempty)
    (he : ∀ x ∈ interior D, InZariskiClosure (Hessian.image π.2 (6*π.1)) (target x)) :
    ∀ x, InZariskiClosure (Hessian.image π.2 (6*π.1)) (target x) := by
  intro x P hp
  obtain ⟨y,hy⟩ := hu
  let f := fun z : Space m h => MvPolynomial.eval (target z) P
  have ha : AnalyticOnNhd ℝ f univ := fun z _ => analytic_test P z
  have hb : AnalyticOnNhd ℝ (fun _ : Space m h => (0:ℂ)) univ := fun _ _ => analyticAt_const
  have hz : f =ᶠ[𝓝 y] fun _ => 0 :=
    (isOpen_interior.eventually_mem hy).mono (fun z hz => he z hz P hp)
  exact ha.eqOn_of_preconnected_of_eventuallyEq hb isPreconnected_univ (mem_univ y) hz (mem_univ x)

theorem common (kh : Khovanskii) (ha : ∀ ε : ℝ, 0 < ε → Approximates D ε s) :
    ∃ π : Pattern m h, valid (s+m) π ∧ ∃ᶠ ε in 𝓝[>] (0:ℝ), tracks D s ε π := by
  apply (frequently_exists_finite (finite_valid (m:=m) (h:=h) (s+m))
    (p:=fun π ε => tracks D s ε π)).mp
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact capture kh hε (ha ε hε)

end Mixed

end MatrixComplexity.AttentionPrecision
