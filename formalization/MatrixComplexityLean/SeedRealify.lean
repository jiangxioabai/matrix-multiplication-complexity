import MatrixComplexityLean.SeedColumns

/-! # An absolute real simulation cost for each whole tensor power -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open BatchedTop1
variable [RCLike F]

def components (a : A → F) (i : Fin 4) (x : A) : ℝ :=
  if i = 0 ∨ i = 1 then RCLike.re (a x) else -RCLike.im (a x)

theorem real_terms {T : Tri F A B C} (ht : Terms T r) :
    CoefficientRankAtMost (fun t : A×B×C => RCLike.re (T t.1 t.2.1 t.2.2)) (4*r) := by
  obtain ⟨a,b,c,h⟩ := ht
  refine ⟨Fin r × Fin 4, Finset.univ,fun t => components (a t.1) t.2,
    fun t j => if t.2 = 0 ∨ t.2 = 2 then RCLike.re (b t.1 j) else RCLike.im (b t.1 j),
    fun t k => if t.2 = 0 ∨ t.2 = 3 then RCLike.re (c t.1 k)
      else if t.2 = 1 then -RCLike.im (c t.1 k) else RCLike.im (c t.1 k),
    by simp [mul_comm],fun t => ?_⟩
  dsimp only
  rw [h,map_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [components,Fin.sum_univ_four,RCLike.mul_re,RCLike.mul_im]
  ring

theorem Full.real [Fintype D] (h : Full F (Fin u) D (Fin v) r) :
    Border (products 1 u (Fintype.card D) v) (4*r) := by
  let A := Entries 1 u (Fintype.card D)
  let B := Entries 1 (Fintype.card D) v
  let C := Entries 1 u v
  let e := (Fintype.equivFin D).symm
  let f : A → Mat F (Fin u) D := fun i => unitV F (i.2.1,e i.2.2)
  let g : B → Mat F D (Fin v) := fun j => unitV F (e j.2.1,j.2.2)
  let G : Tri F A B C → (A×B×C → ℝ) := fun T t => RCLike.re (T t.1 t.2.1 t.2.2)
  have hc : Continuous G := by unfold G; fun_prop
  have h' := BR.pull h f g (fun t : C => t.2)
  have hr := mem_closure_of_continuous (Y := {U : A×B×C → ℝ | CoefficientRankAtMost U (4*r)})
    (f:=G) hc h' (fun _ hT => real_terms hT)
  unfold Border
  apply (show products 1 u (Fintype.card D) v = G (fun i j k =>
      ∑ t, f i (k.2.1,t) * g j (t,k.2.2)) from ?_) ▸ hr
  funext ijk
  simp [products,independentCopies,rectangularCoefficients,G,f,g,
    Prod.ext_iff,ite_mul,mul_ite,ite_and]
  split_ifs <;> simp <;> grind

end MatrixComplexity.LimitedRandomness
