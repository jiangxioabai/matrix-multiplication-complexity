import MatrixComplexityLean.HigherPlan

/-! # Weighted partial derivatives under free linear operations -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


namespace Nonscalar

variable {U V W : Space X} {f g : Val X} {t : ℕ}

variable [DecidableEq X]

abbrev FieldVec (X : Type) := X → Val X

def grad (f : Val X) : FieldVec X := fun i x => deriv (fun t => f (axis x i t)) 0
def Smooth (f : Val X) := ∀ x i, HasDerivAt (fun t => f (axis x i t)) (grad f i x) 0

theorem axis0 (x : Data X) (i : X) : axis x i 0 = x := by funext; simp [axis]

theorem smooth_add (h : Smooth f) (k : Smooth g) :
    Smooth (f+g) ∧ grad (f+g) = grad f + grad g :=
  ⟨fun x i => ((h x i).add (k x i)).differentiableAt.hasDerivAt,
    funext fun i => funext fun x => ((h x i).add (k x i)).deriv⟩

theorem smooth_scale (c : ℝ) (h : Smooth f) : Smooth (c • f) ∧ grad (c • f) = c • grad f :=
  ⟨fun x i => ((h x i).const_mul c).differentiableAt.hasDerivAt,
    funext fun i => funext fun x => ((h x i).const_mul c).deriv⟩

theorem smooth_product (h : Smooth f) (k : Smooth g) :
    Smooth (f*g) ∧ ∀ i x, grad (f*g) i x = grad f i x * g x + f x * grad g i x := by
  refine ⟨fun x i => ((h x i).mul (k x i)).differentiableAt.hasDerivAt,?_⟩
  intro i x
  simpa only [axis0] using! ((h x i).mul (k x i)).deriv

theorem source_deriv (h : f ∈ sources X) : Smooth f ∧ ∀ i, ∃ c : ℝ, grad f i = fun _ => c := by
  induction h using Submodule.span_induction with
  | mem f h =>
    rcases h with ⟨j,rfl⟩|⟨c,rfl⟩
    · have hh (x : Data X) (i : X) :
          HasDerivAt (fun t => axis x i t j) ((Pi.single i 1 : Data X) j) 0 := by
        simpa only [one_mul] using!
          (((hasDerivAt_id' (0:ℝ)).mul_const ((Pi.single i 1 : Data X) j)).const_add (x j))
      exact ⟨fun x i => (hh x i).differentiableAt.hasDerivAt,
        fun i => ⟨_,funext fun x => (hh x i).deriv⟩⟩
    · exact ⟨fun x i => (hasDerivAt_const (0:ℝ) c).differentiableAt.hasDerivAt,
        fun i => ⟨0,funext fun x => (hasDerivAt_const (0:ℝ) c).deriv⟩⟩
  | zero =>
    exact ⟨fun x i => (hasDerivAt_const (0:ℝ) (0:ℝ)).differentiableAt.hasDerivAt,
      fun i => ⟨0,funext fun x => (hasDerivAt_const (0:ℝ) (0:ℝ)).deriv⟩⟩
  | add f g _ _ hf hg =>
    refine ⟨(smooth_add hf.1 hg.1).1,fun i => ?_⟩
    obtain ⟨c,hc⟩ := hf.2 i
    obtain ⟨d,hd⟩ := hg.2 i
    exact ⟨c+d,by rw [(smooth_add hf.1 hg.1).2,Pi.add_apply,hc,hd]; rfl⟩
  | smul a f _ hf =>
    refine ⟨(smooth_scale a hf.1).1,fun i => ?_⟩
    obtain ⟨c,hc⟩ := hf.2 i
    exact ⟨a*c,by rw [(smooth_scale a hf.1).2,Pi.smul_apply,hc]; rfl⟩

theorem Plan.smooth (p : Plan s U) (h : f ∈ U) : Smooth f := by
  induction p generalizing f with
  | start => exact (source_deriv h).1
  | step _ hf hg ih =>
    obtain ⟨y,hy,c,rfl⟩ := decompose h
    exact (smooth_add (ih hy) (smooth_scale c (smooth_product (ih hf) (ih hg)).1).1).1
  | weaken _ _ ih => exact ih h

def weight (v f : Val X) : FieldVec X := fun i => v * grad f i

def adjoint (U W : Space X) : Submodule ℝ (FieldVec X) :=
  Submodule.span ℝ {z | ∃ f ∈ U, ∃ v ∈ W, weight v f = z}

theorem weight_mem {v : Val X} (hf : f ∈ U) (hv : v ∈ W) : weight v f ∈ adjoint U W := by
  apply Submodule.subset_span
  exact ⟨f,hf,v,hv,rfl⟩

theorem adjoint_mono (h : W ≤ V) : adjoint U W ≤ adjoint U V := by
  apply Submodule.span_mono
  rintro _ ⟨f,hf,v,hv,rfl⟩
  exact ⟨f,hf,v,h hv,rfl⟩

theorem adjoint_base {z : FieldVec X} (h : z ∈ adjoint (sources X) W) :
    ∀ i, z i ∈ W := by
  induction h using Submodule.span_induction with
  | mem z h =>
    rintro i
    obtain ⟨f,hf,v,hv,rfl⟩ := h
    obtain ⟨c,hc⟩ := (source_deriv hf).2 i
    rw [weight,hc]
    simpa [Pi.mul_def,Pi.smul_def,mul_comm] using! W.smul_mem c hv
  | zero => exact fun _ => W.zero_mem
  | add _ _ _ _ ih ig => exact fun i => W.add_mem (ih i) (ig i)
  | smul c _ _ ih => exact fun i => W.smul_mem c (ih i)

theorem collect (p : Plan s U) (hg : Smooth g) {z : FieldVec X}
    (h : z ∈ adjoint (joinOne U g) W) :
    ∃ z' ∈ adjoint U W, ∃ v ∈ W, z' + weight v g = z := by
  induction h using Submodule.span_induction with
  | mem z h =>
    obtain ⟨f,hf,v,hv,rfl⟩ := h
    obtain ⟨y,hy,c,rfl⟩ := decompose hf
    refine ⟨_,weight_mem hy hv,c • v,W.smul_mem c hv,?_⟩
    funext i x
    unfold weight
    rw [(smooth_add (p.smooth hy) (smooth_scale c hg).1).2,(smooth_scale c hg).2]
    simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  | zero => exact ⟨0,Submodule.zero_mem _,0,W.zero_mem,by funext i x; simp [weight]⟩
  | add _ _ _ _ ih ik =>
    obtain ⟨y,hy,v,hv,hy'⟩ := ih
    obtain ⟨w,hw,u,hu,hw'⟩ := ik
    refine ⟨_,Submodule.add_mem _ hy hw,v+u,W.add_mem hv hu,?_⟩
    rw [← hy',← hw']
    funext i x
    simp only [weight,Pi.add_apply,Pi.mul_apply]
    ring
  | smul c _ _ ih =>
    obtain ⟨y,hy,v,hv,hy'⟩ := ih
    refine ⟨_,Submodule.smul_mem _ c hy,c • v,W.smul_mem c hv,?_⟩
    rw [← hy']
    funext i x
    simp only [weight,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring

end Nonscalar

end MatrixComplexity.TensorAttention
