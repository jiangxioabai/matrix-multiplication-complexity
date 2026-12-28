import MatrixComplexityLean.TrafficCubic

/-! # Reading out coefficient spaces, including every internal gate -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

open AnalyticTaylor
open ExactPolynomialAttention.JetCircuit (line line_zero line_continuous line_germ)
variable {A₁ A₂ A₃ B₁ B₂ B₃ : Layer Y} {π : Frame X Y} {F G : Scalar X}

variable {q : Task X O} {S R W : State X O}

variable {H L D : Layer Y}

theorem component_eq [Fintype X] (π : Frame X Y) (k : ℕ) (he : F =ᶠ[𝓝 π.base] G) :
    component π k F = component π k G := by
  funext z
  have ht : Tendsto (line π.base (π.variation z)) (𝓝 0) (𝓝 π.base) := by
    simpa using (line_continuous π.base (π.variation z)).continuousAt (x:=0) |>.tendsto
  exact congrArg (PowerSeries.coeff k) (series_congr (ht.eventually he))

theorem component_sum [Fintype I] (π : Frame X Y) (k : ℕ) (F : I → Scalar X)
    (he : ∀ i z, AnalyticAt ℝ (cut π (F i) z) 0) :
    component π k (fun x => ∑ i, F i x) = ∑ i, component π k (F i) := by
  funext z
  rw [Finset.sum_apply]
  have result (S : Finset I) : term k (fun t => ∑ i ∈ S, cut π (F i) z t) =
      ∑ i ∈ S, term k (cut π (F i) z) := by
    induction S using Finset.induction_on with
    | empty => simp [term]
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      rw [term_add (he i z) (Finset.analyticAt_fun_sum S fun j _ => he j z),ih]
  exact result Finset.univ

theorem component_product (h : Has π A₁ A₂ A₃ F) (g : Has π B₁ B₂ B₃ G) :
    component π 2 (F*G) = F π.base • component π 2 G +
      component π 1 F * component π 1 G + G π.base • component π 2 F := by
  funext z
  simpa [component,mul_comm] using! (convolve (h.analytic z) (g.analytic z)).2.1

theorem coord_product (π : Frame X Y) (i j : X) :
    component π 2 (coord i * coord j) = fun z => π.variation z i * π.variation z j := by
  rw [component_product (has_coord (A₂:=⊤) (A₃:=⊤) π i) (has_coord (A₂:=⊤) (A₃:=⊤) π j),
    (coord_components π i).2.1,(coord_components π j).2.1,
    (coord_components π i).1,(coord_components π j).1]
  simp; rfl

theorem output_has [Fintype X] (hs : Sound q S) (ho : IsOpen q.domain) (hx : π.base ∈ q.domain)
    (he : S.done = univ) (hh : ∀ f ∈ S.fast ∪ S.slow, Has π (linear Y) H D f) (i : O) :
    Has π (linear Y) H D (fun x => q.result x i) := by
  obtain ⟨f,hf,h⟩ := hs.result i (by simp [he])
  have eq : f =ᶠ[𝓝 π.base] fun x => q.result x i := (ho.eventually_mem hx).mono h
  have he' := hh f (Or.inr hf)
  refine ⟨fun z => ?_,?_,?_,?_⟩
  · have ht : Tendsto (line π.base (π.variation z)) (𝓝 0) (𝓝 π.base) := by
      simpa using (line_continuous π.base (π.variation z)).continuousAt (x:=0) |>.tendsto
    exact (he'.analytic z).congr (ht.eventually eq)
  · rw [← component_eq _ _ eq]; exact he'.one
  · rw [← component_eq _ _ eq]; exact he'.two
  · rw [← component_eq _ _ eq]; exact he'.three

theorem certificate [Fintype X] (h : ComputesIO q T) (π : Frame X Y)
    (hm : 0 < q.mem) (ho : IsOpen q.domain) (hx : π.base ∈ q.domain) :
    ∃ (p : ℕ) (H L D : Layer Y), p*q.mem ≤ T+q.mem ∧ Book Y q.mem p H L D ∧
      ∀ i, Has π (linear Y) H D (fun x => q.result x i) := by
  obtain ⟨S,t,hr,hd,ht⟩ := h
  obtain ⟨p,hp,H,L,D,hB,h1,_⟩ := hr.account hm hx
  exact ⟨p,H,L,D,hp.bound.trans (Nat.add_le_add_right ht _),hB,
    output_has (hr.sound (initial_sound _)) ho hx hd h1⟩

end MatrixComplexity.Communication
