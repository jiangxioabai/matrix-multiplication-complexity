import MatrixComplexityLean.SeedPure

/-! # Rank four for the symmetrization of three linear factors -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

omit [Fintype A] [Fintype B] [Fintype C]
variable {T : Tri K A B C}

theorem Terms.scale (h : Terms T r) (x : K) :
    Terms (fun a b c => x*T a b c) r := by
  obtain ⟨f,g,u,he⟩ := h
  exact ⟨fun i a => x*f i a,g,u,by simp [he,Finset.mul_sum,mul_assoc]⟩

theorem Terms.total (T : I → Tri K A B C) (h : ∀ i, Terms (T i) r) :
    Terms (fun a b c => ∑ i, T i a b c) (size I*r) := by
  choose f g u he using h
  let φ := (Fintype.equivFinOfCardEq (α:=I × Fin r)
    (show Fintype.card (I × Fin r) = size I*r by simp [size]))
  refine ⟨fun k => f (φ.symm k).1 (φ.symm k).2,fun k => g (φ.symm k).1 (φ.symm k).2,
    fun k => u (φ.symm k).1 (φ.symm k).2,fun a b c => ?_⟩
  rw [← Equiv.sum_comp φ,Fintype.sum_prod_type]
  simp only [he,Equiv.symm_apply_apply]

def sym6 (f g h : A → K) : Tri K A A A :=
  fun x y z => h x*(f y*g z + g y*f z) + h y*(f x*g z + g x*f z) +
    h z*(f x*g y + g x*f y)

theorem polarize [CharZero K] (f g h : A → K) : Terms (sym6 f g h) 4 := by
  let a := f+g+h
  let b := f+g-h
  let c := f-g+h
  let d := f-g-h
  have he := ((((Terms.one a a a).add ((Terms.one b b b).scale (-1))).add
    ((Terms.one c c c).scale (-1))).add (Terms.one d d d)).scale (1/4)
  convert he using 1
  funext x y z
  simp only [a,b,c,d,Pi.add_apply,Pi.sub_apply,sym6]
  ring

def quadratic (a : K) (f g : A → K) (x y : A) := a * (f x * g y + g x * f y)

theorem local_rank [CharZero K] (f g h u : A → K) (a : K) (he : u = 0 ∨ ∃ c : K, f = g ∧ u = c • f) :
    Terms (fun x y z =>
      h x * quadratic a f g y z + h y * quadratic a f g x z +
      h z * quadratic a f g x y + u x * quadratic a f g y z) 4 := by
  rcases he with rfl|⟨c,rfl,rfl⟩
  · convert (polarize f g h).scale a using 1
    funext x y z
    simp only [sym6,quadratic,Pi.zero_apply]
    ring
  · convert (polarize f f (fun x => h x + (c • f) x/3)).scale a using 1
    funext x y z
    simp only [sym6,quadratic,Pi.smul_apply,smul_eq_mul]
    ring

end MatrixComplexity.LimitedRandomness
