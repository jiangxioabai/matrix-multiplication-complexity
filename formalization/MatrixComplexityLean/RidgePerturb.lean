import MatrixComplexityLean.RidgeRect
import MatrixComplexityLean.RidgeFieldDesign
import MatrixComplexityLean.RidgeObstruction

/-! # Independent perturbations of the computed input coordinates -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

variable {r k : ℕ} [Algebra ℝ K] [Algebra ℂ K] (s : Env r k X K) (o : Fin r)

def perturb (f : X → K) : Diff K := s.d (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) f))

theorem perturb_W (a b : Fin r) (f : X → K) : perturb s f (W s o a b) = 0 := by
  have ht (c : Bool) (l i : Fin r) : perturb s f (col s o c l i) = 0 := by
    simp only [col,perturb,Derivation.leibniz,s.dt,factor,Matrix.of_apply,map_add,
      diff_shear,s.dz,Sum.elim_inl,smul_zero,add_zero]
  simp [W,map_sum,Derivation.leibniz,ht]

theorem perturb_block (b : Bool) (a : Fin r) (l : Fin k) (f : X → K) :
    perturb s f (block s b a l) = 0 := by
  simp [perturb,block,s.dz]

theorem perturb_Z (a b : Fin r) (f : X → K) : perturb s f (Z s o a b) = 0 := by
  simp [Z,Matrix.mul_apply,map_sum,Derivation.leibniz,perturb_block,perturb_W]

attribute [-instance] Module.complexToReal in
theorem dual_add [DecidableEq X] (g : X → K) (b : K) (hb : b ≠ 0)
    (hg : ∀ f i, perturb s f (g i) = 0) (h : ∀ f, perturb s f b = 0) :
    Dual (fun i => g i + b * noise s i) := by
  intro j
  let f := fun i => if i = j then b⁻¹ else 0
  refine ⟨perturb s f,?_⟩
  intro i
  have hh : perturb s f (noise s i) = f i := by rw [perturb,noise,s.dz]; rfl
  rw [map_add,(perturb s f).leibniz,h,hg,hh,smul_zero,zero_add,add_zero,smul_eq_mul]
  simp [f,mul_ite,hb]

variable {n d m : ℕ} (hn : 2*k + 4*r ≤ n) (hd : 2*r ≤ d)

def recX : Design n d K := designWithPole hn hd (block s false) (block s true)ᵀ (W s o)

theorem recX_at : s.N.bridge.Mat (fun _ => recX s o hn hd) (recX s o hn hd) := by
  intro i j
  have hb (b : Bool) (i : Fin r) (j : Fin k) : s.N.At (block s b i j) (block s b i j) :=
    s.nc _ (s.cz _)
  have hz (a b : Fin r) : s.N.At (Z s o a b) (Z s o a b) := by
    rw [Z,Matrix.add_apply,Matrix.mul_apply]
    exact (Place.total _ fun l _ => (hb false a l).mul (hb true b l)).add (W_at s o a b)
  exact design_lift hn hd _ _ _ (fun x => s.N.At x x) s.N.scalar (fun _ h => h.neg)
    (fun c _ h => (s.N.scalar c).mul h) (hb false) (fun a b => hb true b a) hz i j

theorem recX_plain (u v : Fin m ↪ Fin r) (i : Fin n) (j : Fin d) :
    s.V.Plain (rect s o u v) (recX s o hn hd i j) := by
  have hc (c : ℂ) : s.V.Frozen (rect s o u v) (algebraMap ℂ K c) :=
    Stillrect s o u v (still_flat s o ⟨s.ct _,fun _ => s.dc _ _⟩) (fun p => s.good p (s.ct _))
  exact design_lift hn hd _ _ _ _ (fun c => (hc c).plain) (fun _ h => h.neg)
    (fun c _ h => (hc c).mul h) (block_plain s o u v false)
    (fun a b => block_plain s o u v true b a) (Z_plain s o u v) i j

attribute [-instance] Module.complexToReal in
theorem perturb_recX (i : Fin n) (j : Fin d) (f : X → K) :
    perturb s f (recX s o hn hd i j) = 0 := by
  have h (c : ℂ) : perturb s f (algebraMap ℂ K c) = 0 := s.dc _ _
  refine design_lift hn hd (block s false) (block s true)ᵀ (W s o)
    (fun x => perturb s f x = 0) h (fun _ hx => by rw [map_neg,hx,neg_zero]) ?_
    (fun a b => perturb_block _ _ _ _ _) (fun a b => perturb_block _ _ _ _ _)
    (fun a b => perturb_Z s o a b f) i j
  intro c x hx
  rw [(perturb s f).leibniz,h,hx,smul_zero,smul_zero,add_zero]

end MatrixComplexity.RidgePrediction
