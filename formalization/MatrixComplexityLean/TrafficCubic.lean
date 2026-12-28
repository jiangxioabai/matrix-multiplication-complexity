import MatrixComplexityLean.TrafficPolar

/-! # Cubic polarization using at most four times fast memory at each site -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {D : Set (Data Y → ℝ)} {H L P : Layer Y} {c : ℕ}
  (x : I → Data Y) (y : J → Data Y) (z : K → Data Y)

theorem combine [Fintype A] {F : Data Y → ℝ} {u : A → Data Y → ℝ}
    (h : F ∈ linear Y * Submodule.span ℝ (range u)) :
    ∃ g : A → Data Y → ℝ, (∀ i, g i ∈ linear Y) ∧ F = ∑ i, g i * u i := by
  refine Submodule.mul_induction_on h ?_ ?_
  · intro x hx y hy
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
    refine ⟨fun i => c i • x, fun i => (linear Y).smul_mem _ hx,?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by funext z; simp; ring
  · intro x y hx hy
    obtain ⟨g,hg,rfl⟩ := hx
    obtain ⟨j,hj,rfl⟩ := hy
    refine ⟨g+j,fun i => (linear Y).add_mem (hg i) (hj i),?_⟩
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem compress {E : Set (Data Y → ℝ)} (hd : Small D a) (he : Small E a)
    (hl : Submodule.span ℝ D ≤ linear Y)
    (hq : Submodule.span ℝ E ≤ Submodule.span ℝ D * Submodule.span ℝ D)
    {F : Data Y → ℝ}
    (hf : F ∈ Submodule.span ℝ D * (Submodule.span ℝ D * Submodule.span ℝ D) ⊔
      linear Y * Submodule.span ℝ E) :
    ∃ A, Small A (a+a) ∧ Submodule.span ℝ A ≤ linear Y ∧
      F ∈ Submodule.span ℝ A * (Submodule.span ℝ A * Submodule.span ℝ A) := by
  obtain ⟨i,u,hi,rfl⟩ := he.enum
  obtain ⟨f,hf',g,hg,rfl⟩ := Submodule.mem_sup.mp hf
  obtain ⟨w,hw,rfl⟩ := combine hg
  let U := Submodule.span ℝ (D ∪ range w)
  have h : Submodule.span ℝ D ≤ U := Submodule.span_mono subset_union_left
  have ht : Submodule.span ℝ D * Submodule.span ℝ D ≤ U*U := mul_le_mul' h h
  refine ⟨_,hd.union ((Small.range w).mono Subset.rfl (by simpa)),?_,?_⟩
  · apply Submodule.span_le.mpr
    rintro f (hf|⟨j,rfl⟩)
    · exact hl (Submodule.subset_span hf)
    · exact hw j
  · apply (U*(U*U)).add_mem ((mul_le_mul' h ht) hf')
    exact (U*(U*U)).sum_mem fun j _ => Submodule.mul_mem_mul
      (Submodule.subset_span (Or.inr (mem_range_self j))) (ht (hq (Submodule.subset_span (mem_range_self j))))

def trio (x : I → Data Y) (y : J → Data Y) (z : K → Data Y) (F : Data Y → ℝ) :
    Data (I × J × K) := fun e =>
  let a := x e.1
  let b := y e.2.1
  let c := z e.2.2
  F (a+b+c) - F (a+b) - F (a+c) - F (b+c) + F a + F b + F c

theorem trio_add (F G : Data Y → ℝ) : trio x y z (F+G) = trio x y z F + trio x y z G := by
  funext e; simp [trio]; ring

theorem trio_box (hd : Small D a) (hl : Submodule.span ℝ D ≤ linear Y)
    {F : Data Y → ℝ} (hf : F ∈ Submodule.span ℝ D * (Submodule.span ℝ D * Submodule.span ℝ D)) :
    Narrow a a a (trio x y z F) := by
  let V := box (points x D) (points y D) (points z D)
  have h {u v w} (hu : u ∈ D) (hv : v ∈ D) (hw : w ∈ D) :
      simple (u ∘ x) (v ∘ y) (w ∘ z) ∈ V :=
    in_box (show u ∘ x ∈ points x D from ⟨u,hu,rfl⟩) ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩
  refine ⟨_,_,_,hd.image (fun f => f ∘ x),hd.image (fun f => f ∘ y),hd.image (fun f => f ∘ z),?_⟩
  rw [Submodule.span_mul_span,Submodule.span_mul_span] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u,hu,_,⟨v,hv,w,hw,rfl⟩,rfl⟩ := hf
    have a := hl (Submodule.subset_span hu)
    have b := hl (Submodule.subset_span hv)
    have c := hl (Submodule.subset_span hw)
    apply Set.mem_of_eq_of_mem _ (V.add_mem (V.add_mem (V.add_mem (h hu hv hw) (h hu hw hv))
      (V.add_mem (h hv hu hw) (h hv hw hu))) (V.add_mem (h hw hu hv) (h hw hv hu)))
    funext e
    simp only [trio,simple,Pi.mul_apply,Pi.add_apply,a _ _,b _ _,c _ _,Function.comp_apply]
    ring
  | zero => rw [show trio x y z 0 = 0 by funext e;simp [trio]]; exact V.zero_mem
  | add a b _ _ ha hb => rw [trio_add]; exact V.add_mem ha hb
  | smul c f _ hf =>
    apply Set.mem_of_eq_of_mem _ (V.smul_mem c hf)
    funext e; simp [trio]; ring

theorem Book.cubic (h : Book Y M p H L P) {F : Data Y → ℝ} (hf : F ∈ P) :
    Cover (4*M) (4*M) (4*M) (trio x y z F) p := by
  induction h generalizing F with
  | nil =>
    have hh : F = 0 := by simpa using hf
    rw [hh,show trio x y z 0 = 0 by funext e;simp [trio]]
    exact .zero
  | append _ ha hb hl hq ih =>
    obtain ⟨G,hg,Q,hq',rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨E,he,he',hQ⟩ := compress ha hb hl hq hq'
    rw [trio_add]
    exact .add (ih hg) (.one (trio_box x y z (he.mono Subset.rfl (by omega)) he' hQ))

end MatrixComplexity.Communication
