import MatrixComplexityLean.TrafficTaylor

/-! # Linear spaces carrying the first three coefficients on every input line -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

abbrev Layer (Y : Type) := Submodule ℝ (Data Y → ℝ)

def linear (Y : Type) : Layer Y where
  carrier := {f | ∀ x y, f (x+y) = f x + f y}
  add_mem' := by
    intro f g hf hg x y
    simp only [Pi.add_apply,hf x y,hg x y]; ring
  zero_mem' := by intro x y; simp
  smul_mem' := by intro c f h x y; simp [h x y,mul_add]

structure Frame (X Y : Type) where
  base : Data X
  variation : Data Y → Data X
  add : ∀ x y, variation (x+y) = variation x + variation y


open AnalyticTaylor
open ExactPolynomialAttention.JetCircuit (line line_zero line_continuous line_germ)
variable {A₁ A₂ A₃ B₁ B₂ B₃ : Layer Y} {π : Frame X Y} {F G : Scalar X}


def cut (π : Frame X Y) (F : Scalar X) (z : Data Y) : Curve :=
  fun t => F (line π.base (π.variation z) t)

@[simp] theorem cut_zero (π : Frame X Y) (F : Scalar X) (z : Data Y) :
    cut π F z 0 = F π.base := by simp [cut]

def component (π : Frame X Y) (k : ℕ) (F : Scalar X) (z : Data Y) := term k (cut π F z)

structure Closed (A₁ A₂ A₃ : Layer Y) : Prop where
  two : A₁ * A₁ ≤ A₂
  three : A₁ * A₂ ≤ A₃

structure Has (π : Frame X Y) (A₁ A₂ A₃ : Layer Y) (F : Scalar X) : Prop where
  analytic : ∀ z, AnalyticAt ℝ (cut π F z) 0
  one : component π 1 F ∈ A₁
  two : component π 2 F ∈ A₂
  three : component π 3 F ∈ A₃

theorem Has.weaken (h : Has π A₁ A₂ A₃ F) (i : A₁ ≤ B₁) (j : A₂ ≤ B₂) (k : A₃ ≤ B₃) :
    Has π B₁ B₂ B₃ F := ⟨h.analytic,i h.one,j h.two,k h.three⟩

theorem has_const (π : Frame X Y) (c : ℝ) : Has π A₁ A₂ A₃ (fun _ => c) := by
  have he (k : ℕ) : component π (k+1) (fun _ => c) = 0 := by
    funext z; change PowerSeries.coeff (k+1) (series 0 (fun _ => c)) = 0
    simp [PowerSeries.coeff_C]
  refine ⟨fun _ => analyticAt_const,?_,?_,?_⟩
  · rw [he 0]; exact A₁.zero_mem
  · rw [he 1]; exact A₂.zero_mem
  · rw [he 2]; exact A₃.zero_mem

theorem coord_components (π : Frame X Y) (i : X) :
    component π 1 (coord i) = (fun z => π.variation z i) ∧
    component π 2 (coord i) = 0 ∧ component π 3 (coord i) = 0 := by
  have e (z : Data Y) : series 0 (cut π (coord i) z) =
      ExactPolynomialAttention.JetCircuit.affineSeries (π.base i) (π.variation z i) :=
    (line_germ _ _ _).correct
  refine ⟨?_,?_,?_⟩ <;> funext z <;>
    norm_num [component,term,e,ExactPolynomialAttention.JetCircuit.affineSeries,
      PowerSeries.coeff_C,PowerSeries.coeff_C_mul,PowerSeries.coeff_X]

theorem has_coord (π : Frame X Y) (i : X) : Has π (linear Y) A₂ A₃ (coord i) := by
  obtain ⟨h₁,h₂,h₃⟩ := coord_components π i
  refine ⟨fun z => (line_germ π.base (π.variation z) i).analytic,?_,?_,?_⟩
  · rw [h₁]; intro x y; simp [π.add]
  · rw [h₂]; exact A₂.zero_mem
  · rw [h₃]; exact A₃.zero_mem

theorem Has.add (h : Has π A₁ A₂ A₃ F) (g : Has π A₁ A₂ A₃ G) : Has π A₁ A₂ A₃ (F+G) := by
  have he (n) : component π n (F+G) = component π n F + component π n G :=
    funext fun z => term_add (h.analytic z) (g.analytic z) _
  refine ⟨fun z => (h.analytic z).fun_add (g.analytic z),?_,?_,?_⟩
  · rw [he]; exact A₁.add_mem h.one g.one
  · rw [he]; exact A₂.add_mem h.two g.two
  · rw [he]; exact A₃.add_mem h.three g.three

theorem Has.sub (h : Has π A₁ A₂ A₃ F) (g : Has π A₁ A₂ A₃ G) : Has π A₁ A₂ A₃ (F-G) := by
  have he (n) : component π n (F-G) = component π n F - component π n G :=
    funext fun z => term_sub (h.analytic z) (g.analytic z) _
  refine ⟨fun z => (h.analytic z).fun_sub (g.analytic z),?_,?_,?_⟩
  · rw [he]; exact A₁.sub_mem h.one g.one
  · rw [he]; exact A₂.sub_mem h.two g.two
  · rw [he]; exact A₃.sub_mem h.three g.three

theorem Has.mul (h : Has π A₁ A₂ A₃ F) (g : Has π A₁ A₂ A₃ G)
    (hc : Closed A₁ A₂ A₃) : Has π A₁ A₂ A₃ (F*G) := by
  have e (z) := convolve (h.analytic z) (g.analytic z)
  simp only [cut_zero] at e
  refine ⟨fun z => (h.analytic z).fun_mul (g.analytic z),?_,?_,?_⟩
  · apply Set.mem_of_eq_of_mem _ (A₁.add_mem (A₁.smul_mem (F π.base) g.one)
      (A₁.smul_mem (G π.base) h.one))
    funext z; simpa [component,mul_comm] using! (e z).1
  · apply Set.mem_of_eq_of_mem _ (A₂.add_mem (A₂.add_mem (A₂.smul_mem (F π.base) g.two)
      (hc.two (Submodule.mul_mem_mul h.one g.one))) (A₂.smul_mem (G π.base) h.two))
    funext z; simpa [component,mul_comm] using! (e z).2.1
  · apply Set.mem_of_eq_of_mem _ (A₃.add_mem (A₃.add_mem (A₃.add_mem (A₃.smul_mem (F π.base) g.three)
      (hc.three (Submodule.mul_mem_mul h.one g.two))) (hc.three (Submodule.mul_mem_mul g.one h.two)))
      (A₃.smul_mem (G π.base) h.three))
    funext z; simpa [component,mul_comm] using! (e z).2.2

theorem Has.comp (h : Has π A₁ A₂ A₃ F) (hc : Closed A₁ A₂ A₃)
    (g : Curve) (hg : AnalyticAt ℝ g (F π.base)) : Has π A₁ A₂ A₃ (fun x => g (F x)) := by
  have ha (z) : AnalyticAt ℝ g (cut π F z 0) := by rwa [cut_zero]
  have e (z) := chain (h.analytic z) (ha z)
  simp only [cut_zero] at e
  have h2 := hc.two (Submodule.mul_mem_mul h.one h.one)
  refine ⟨fun z => (ha z).comp (h.analytic z),?_,?_,?_⟩
  · apply Set.mem_of_eq_of_mem _ (A₁.smul_mem (slope₁ g (F π.base)) h.one)
    exact funext fun z => (e z).1
  · apply Set.mem_of_eq_of_mem _ (A₂.add_mem (A₂.smul_mem (slope₁ g (F π.base)) h.two)
      (A₂.smul_mem (slope₂ g (F π.base)) h2))
    funext z; simpa [component,sq] using! (e z).2.1
  · apply Set.mem_of_eq_of_mem _ (A₃.add_mem (A₃.add_mem (A₃.smul_mem (slope₁ g (F π.base)) h.three)
      (A₃.smul_mem (2*slope₂ g (F π.base)) (hc.three (Submodule.mul_mem_mul h.one h.two))))
      (A₃.smul_mem (slope₃ g (F π.base)) (hc.three (Submodule.mul_mem_mul h.one h2))))
    funext z; simpa [component,pow_succ,mul_assoc] using! (e z).2.2

theorem propagate {U : Set (Data X)} {A : Set (Scalar X)}
    (hb : π.base ∈ U) (hc : Closed A₁ A₂ A₃)
    (ha : ∀ f ∈ A, Has π A₁ A₂ A₃ f)
    (hf : F ∈ Generated U A) : Has π A₁ A₂ A₃ F := by
  apply hf _ ha
  intro B f g h
  have get {u} (hu : Available B u) : Has π A₁ A₂ A₃ u := by
    rcases hu with hu|⟨c,rfl⟩
    · exact h _ hu
    · exact has_const _ _
  cases g with
  | copy a => exact get a
  | add a b => exact (get a).add (get b)
  | sub a b => exact (get a).sub (get b)
  | mul a b => exact (get a).mul (get b) hc
  | div a b e =>
    rw [div_eq_mul_inv]
    exact (get a).mul ((get b).comp hc (fun x => x⁻¹) (analyticAt_id.inv (e _ hb))) hc
  | exp a => exact (get a).comp hc _ analyticAt_rexp
  | log a e => exact (get a).comp hc _ (analyticAt_log (e _ hb))

end MatrixComplexity.Communication
