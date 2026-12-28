import MatrixComplexityLean.HigherSixteen
import MatrixComplexityLean.HigherQuad

/-! # Recovering each four-mode basis coefficient by polarization -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


namespace Flatten

open Matrix
variable {u v c : ℕ} {L : Format n d →ₗ[ℝ] Block u v}
abbrev Point (n d : ℕ) := Data (PVars n d)

def outer4 (q k r : Data (Row n d)) (z : Data (Triple n)) : Format n d :=
  fun p => q p.1 * k p.2.1 * r p.2.2.1 * z p.2.2.2

def qs (x : Point n d) (i : Row n d) := x (.inl (.inl i))
def ks (x : Point n d) (i : Row n d) := x (.inl (.inr (.inl i)))
def rs (x : Point n d) (i : Row n d) := x (.inl (.inr (.inr i)))
def zs (x : Point n d) (i : Triple n) := x (.inr i)

def input4 (x : Point n d) := outer4 (qs x) (ks x) (rs x) (zs x)
def atom (t : Key n d) : Format n d :=
  outer4 (Pi.single (t.1.1,t.2) 1) (Pi.single (t.1.2.1,t.2) 1)
    (Pi.single (t.1.2.2,t.2) 1) (Pi.single t.1 1)

theorem core_eq (n d : ℕ) : core n d = ∑ t, atom t := by
  funext p
  rw [Finset.sum_apply, Finset.sum_eq_single (p.2.2.2,p.1.2)]
  · simp [core,point,atom,outer4,Pi.single_apply,Prod.ext_iff]
    split_ifs <;> norm_num <;> grind
  · rintro ⟨x,y⟩ _ h
    by_cases hx : x = p.2.2.2
    · have hy : p.1.2 ≠ y := fun he => h (Prod.ext hx he.symm)
      simp [atom,outer4,Pi.single_apply,Prod.ext_iff,hy]
    · simp [atom,outer4,Pi.single_eq_of_ne (Ne.symm hx)]
  · simp

def chart (L : Format n d →ₗ[ℝ] Block u v) (x : Point n d) := L (input4 x)

theorem chart_regular (L : Format n d →ₗ[ℝ] Block u v) (b : Point n d) :
    Regular (chart L) b := by
  have ha : AnalyticAt ℝ (input4 (n:=n) (d:=d)) b := by
    have h (i : PVars n d) : AnalyticAt ℝ (fun x : Point n d => x i) b :=
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : PVars n d => ℝ) i).analyticAt b
    apply analyticAt_pi_iff.mpr
    intro p
    exact (((h (.inl (.inl p.1))).fun_mul (h (.inl (.inr (.inl p.2.1))))).fun_mul
      (h (.inl (.inr (.inr p.2.2.1))))).fun_mul (h (.inr p.2.2.2))
  intro i j
  let f : Format n d →ₗ[ℝ] ℝ := ⟨⟨fun x => L x i j,by intros; simp⟩,by intros; simp⟩
  exact (f.toContinuousLinearMap.analyticAt _).comp ha

theorem diff_step {F G : Point n d → Format n d} (L : Format n d →ₗ[ℝ] Block u v)
    (i : PVars n d) (h : ∀ x, Regular (fun y => L (F y)) x)
    (he : ∀ x (t : ℝ), F (x + t • (Pi.single i 1 : Point n d)) = F x + t • G x) :
    diff (Pi.single i 1) (fun x => L (F x)) = fun x => L (G x) := by
  funext x
  ext k l
  apply ((h x).entry _ k l).unique
  simp only [he,map_add,map_smul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const (L (G x) k l)).const_add (L (F x) k l))

def qDir (i : Row n d) : Point n d := Pi.single (.inl (.inl i)) 1
def kDir (i : Row n d) : Point n d := Pi.single (.inl (.inr (.inl i))) 1
def rDir (i : Row n d) : Point n d := Pi.single (.inl (.inr (.inr i))) 1
def zDir (i : Triple n) : Point n d := Pi.single (.inr i) 1

def directions (t : Key n d) :=
  [qDir (t.1.1,t.2),kDir (t.1.2.1,t.2),rDir (t.1.2.2,t.2),zDir (d:=d) t.1]

theorem polarize (L : Format n d →ₗ[ℝ] Block u v) (b : Point n d) (t : Key n d) :
    iter (chart L) (directions t) b = L (atom t) := by
  let i := (t.1.1,t.2)
  let j := (t.1.2.1,t.2)
  let k := (t.1.2.2,t.2)
  let F (x : Point n d) := outer4 (Pi.single i 1) (ks x) (rs x) (zs x)
  let G (x : Point n d) := outer4 (Pi.single i 1) (Pi.single j 1) (rs x) (zs x)
  let H (x : Point n d) := outer4 (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (zs x)
  have hf : diff (qDir i) (chart L) = fun x => L (F x) := by
    apply diff_step (F:=input4) (G:=F) L _ (chart_regular L)
    intro x a
    funext p
    simp only [input4,outer4,F,qs,ks,rs,zs,Pi.single_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,if_false,mul_zero,add_zero]
    ring
  have hf' (x) : Regular (fun x => L (F x)) x := by
    rw [← hf]; exact (chart_regular L x).dif _
  have hg : diff (kDir j) (fun x => L (F x)) = fun x => L (G x) := by
    apply diff_step (G:=G) L _ hf'
    intro x a
    funext p
    simp only [outer4,F,G,ks,rs,zs,Pi.single_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,if_false,mul_zero,add_zero]
    ring
  have hg' (x) : Regular (fun x => L (G x)) x := by
    rw [← hg]; exact (hf' x).dif _
  have hh : diff (rDir k) (fun x => L (G x)) = fun x => L (H x) := by
    apply diff_step (G:=H) L _ hg'
    intro x a
    funext p
    simp only [outer4,G,H,rs,zs,Pi.single_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,if_false,mul_zero,add_zero]
    ring
  have hh' (x) : Regular (fun x => L (H x)) x := by
    rw [← hh]; exact (hg' x).dif _
  have ht : diff (zDir t.1) (fun x => L (H x)) = fun _ => L (atom t) := by
    apply diff_step (G:=fun _ => atom t) L _ hh'
    intro x a
    funext p
    simp only [outer4,H,i,j,k,atom,zs,Pi.single_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,if_false,mul_zero,add_zero]
    ring
  change iter (chart L) [qDir i,kDir j,rDir k,zDir t.1] b = _
  rw [iter,hf,iter,hg,iter,hh,iter,ht,iter]

end Flatten

end MatrixComplexity.TensorAttention
