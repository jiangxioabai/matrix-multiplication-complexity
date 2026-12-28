import MatrixComplexityLean.SeedQuadratic

/-! # Choosing a single linear root identity on the whole parameter space -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Geometry.Double

variable [Fintype I] {c l : I → ℝ} {a b t z : ℝ}

variable {W : Type} [AddCommGroup W] [Module ℝ W]

def quadratic (f : W → ℝ) :=
  ∀ x y : W, ∃ b : ℝ, ∀ t : ℝ, f (x+t • y) = f x + t*b + t^2*f y

theorem quadratic.open_line {f : W → ℝ} (h : quadratic f) (x y : W) (he : f x ≠ 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), f (x+t • y) ≠ 0 := by
  obtain ⟨b,hb⟩ := h x y
  simp_rw [hb]
  exact (show Continuous (fun t : ℝ => f x + t*b + t^2*f y) by fun_prop).continuousAt.eventually_ne
    (by simpa using he)

theorem quadratic.persists {f : W → ℝ} (h : quadratic f) (x y : W)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), f (x+t • y) = 0) : f y = 0 := by
  obtain ⟨b,hb⟩ := h x y
  have hx : f x = 0 := by simpa using he.self_of_nhds
  refine (two_coeff (x:=b) (y:=f y) ?_).2
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
  rw [hb,hx,zero_add] at ht
  apply mul_left_cancel₀ (show t ≠ 0 from hn)
  linear_combination ht

theorem simultaneous (g : W → ℝ) (hg : quadratic g) (h0 : ∃ x, g x ≠ 0)
    (f : I → W → ℝ) (hf : ∀ i, quadratic (f i)) (h : ∀ i, ∃ x, f i x ≠ 0)
    (s : Finset I) : ∃ x, g x ≠ 0 ∧ ∀ i ∈ s, f i x ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert i s hi ih =>
    obtain ⟨x,hx,hs⟩ := ih
    obtain ⟨y,hy⟩ := h i
    have ht : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j ∈ s, f j (x+t • y) ≠ 0 :=
      (eventually_all_finset s).mpr fun j hj => (hf j).open_line _ y (hs j hj)
    by_contra! he
    apply hy
    apply (hf i).persists x y
    filter_upwards [ht,hg.open_line x y hx] with t ht hg
    obtain ⟨j,hj,hz⟩ := he _ hg
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hz
    · exact (ht j hj hz).elim

theorem common_root (g r a b : W → ℝ) (l : I → W → ℝ)
    (hg : quadratic g) (h0 : ∃ x, g x ≠ 0)
    (hf : ∀ i, quadratic (fun x => chi (a x) (b x) (l i x)))
    (hr : ∀ x, resolved (a x) (b x) (g x) (r x) (fun i => l i x)) :
    ∃ i, ∀ x, chi (a x) (b x) (l i x) = 0 := by
  by_contra! hn
  obtain ⟨x,hx,ht⟩ := simultaneous g hg h0 (fun i x => chi (a x) (b x) (l i x)) hf hn Finset.univ
  obtain ⟨i,hi⟩ := (hr x).root hx
  exact ht i (Finset.mem_univ _) hi

end Geometry.Double

end MatrixComplexity.LimitedRandomness
