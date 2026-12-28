import MatrixComplexityLean.TrafficBoxes

/-! # Polarization and the exact local dimensions for quadratic outputs -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {D : Set (Data Y → ℝ)} {H L P : Layer Y} {c : ℕ}
  (x : I → Data Y) (y : J → Data Y) (z : K → Data Y)

def points (x : I → Data Y) (D : Set (Data Y → ℝ)) := (fun f => f ∘ x) '' D

def pairPart (f : Data Y → ℝ) (i j : Data Y) := f (i+j) - f i - f j

def recover (x : I → Data Y) (y : J → Data Y) (F : K → Data Y → ℝ) : Data (I × J × K) :=
  fun e => pairPart (F e.2.2) (x e.1) (y e.2.1)

theorem section_box (h : Submodule.span ℝ D ≤ linear Y) {g : Data K} {E : Set (Data K)}
    (hg : g ∈ E) {f : Data Y → ℝ} (hf : f ∈ Submodule.span ℝ D * Submodule.span ℝ D) :
    (fun e : I × J × K => pairPart f (x e.1) (y e.2.1) * g e.2.2) ∈
    box (points x D) (points y D) E := by
  let V := box (points x D) (points y D) E
  rw [Submodule.span_mul_span] at hf
  induction hf using Submodule.span_induction with
  | mem f h' =>
    obtain ⟨u,hu,v,hv,rfl⟩ := h'
    have a := h (Submodule.subset_span hu)
    have b := h (Submodule.subset_span hv)
    apply Set.mem_of_eq_of_mem _ (V.add_mem
      (in_box (show u ∘ x ∈ points x D from ⟨u,hu,rfl⟩) ⟨v,hv,rfl⟩ hg)
      (in_box ⟨v,hv,rfl⟩ ⟨u,hu,rfl⟩ hg))
    funext e
    simp only [pairPart,Pi.mul_apply,Pi.add_apply,a _ _,b _ _,simple,Function.comp_apply]
    ring
  | zero => simpa [pairPart,Pi.zero_def] using V.zero_mem
  | add a b _ _ ha hb =>
    apply Set.mem_of_eq_of_mem _ (V.add_mem ha hb)
    funext e; simp [pairPart]; ring
  | smul c a _ ha =>
    apply Set.mem_of_eq_of_mem _ (V.smul_mem c ha)
    funext e; simp [pairPart]; ring

theorem recover_one {E : Set (Data Y → ℝ)} (hD : Small D a) (hE : Small E b)
    (h : Submodule.span ℝ D ≤ linear Y) (he : Submodule.span ℝ E ≤ Submodule.span ℝ D * Submodule.span ℝ D)
    {F : K → Data Y → ℝ} (hf : ∀ k, F k ∈ Submodule.span ℝ E) :
    Narrow a a b (recover x y F) := by
  obtain ⟨l,u,hl,rfl⟩ := hE.enum
  choose t ht using fun k => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hf k)
  let G (i : Fin l) (k : K) := t k i
  refine ⟨_,_,_,hD.image (fun f => f ∘ x),hD.image (fun f => f ∘ y),
    (Small.range G).mono Subset.rfl (by simpa),?_⟩
  let g (i : Fin l) (e : I × J × K) := pairPart (u i) (x e.1) (y e.2.1) * G i e.2.2
  have heq : recover x y F = ∑ i, g i := by
    funext e
    simp only [recover,pairPart,← ht,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,g,G,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => section_box x y h (mem_range_self i)
    (he (Submodule.subset_span (mem_range_self i)))

theorem recover_add (F G : K → Data Y → ℝ) :
    recover x y (F+G) = recover x y F + recover x y G := by
  funext e; simp [recover,pairPart]; ring

theorem split_family {F : K → Data Y → ℝ} (hf : ∀ k, F k ∈ H ⊔ L) :
    ∃ G Q : K → Data Y → ℝ, (∀ k, G k ∈ H) ∧ (∀ k, Q k ∈ L) ∧ F = G+Q := by
  choose G hg Q hq he using fun k => Submodule.mem_sup.mp (hf k)
  exact ⟨G,Q,hg,hq,funext fun k => (he k).symm⟩

theorem Book.retained (h : Book Y M p H L P) {F : K → Data Y → ℝ} (hf : ∀ k, F k ∈ H) :
    Cover (2*M) (2*M) (2*M) (recover x y F) p := by
  induction h generalizing F with
  | nil =>
    have hh : F = 0 := funext fun k => by simpa using hf k
    rw [hh,show recover x y (0 : K → Data Y → ℝ) = 0 by funext e;simp [recover,pairPart]]
    exact .zero
  | append _ ha hb hl hq ih =>
    obtain ⟨G,Q,hg,hq',rfl⟩ := split_family hf
    rw [recover_add]
    exact .add (ih hg) (.one (recover_one x y ha hb hl hq hq'))

theorem Book.internal (h : Book Y M p H L P) {F : K → Data Y → ℝ} (hf : ∀ k, F k ∈ L) :
    Cover (2*M) (2*M) ((2*M)*(2*M)) (recover x y F) p := by
  induction h generalizing F with
  | nil =>
    have hh : F = 0 := funext fun k => by simpa using hf k
    rw [hh,show recover x y (0 : K → Data Y → ℝ) = 0 by funext e;simp [recover,pairPart]]
    exact .zero
  | append _ ha _ hl _ ih =>
    obtain ⟨G,Q,hg,hq,rfl⟩ := split_family hf
    obtain ⟨V,hv,hv'⟩ := ha.square
    rw [recover_add]
    exact .add (ih hg) (.one (recover_one x y ha hv hl hv'.le (fun k => by rw [hv'];exact hq k)))

end MatrixComplexity.Communication
