import MatrixComplexityLean.TrafficMarkers
import MatrixComplexityLean.TrafficProjection
import MatrixComplexityLean.TrafficProducts

/-! # Independent matrix multiplication forms in the cubic term -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {G : ℕ} (e : Layout G s n d)
open ExactPolynomialAttention.JetCircuit (line)

open AttentionPrecision (att mean value)
variable [NeZero n]

def triangle (z : Data (Bank G s)) (g : Fin G) (i : Fin s) :=
  ∑ j, ∑ c, Xc z g i j * Zc z g j c * Yc z g i c

def num (x : Data (Inputs n d)) (i : Fin n) := ∑ j, Real.exp (score x i j) * x (vPort j)
def den (x : Data (Inputs n d)) (i : Fin n) := ∑ j, Real.exp (score x i j)

theorem third_num (z : Data (Bank G s)) (g : Fin G) (i : Fin s) :
    Third (fun t => num (probe e z t) (e.q (g,i))) (4 * triangle z g i) := by
  let f (t : ℝ) (y : Fin n) := Real.exp (score (probe e z t) (e.q (g,i)) y) *
    probe e z t (vPort y)
  have he (t : ℝ) : num (probe e z t) (e.q (g,i)) =
      ∑ k : Fin G, ∑ j : Fin s, ∑ σ : Bool, ∑ τ : Bool, f t (e.k (k,j,σ,τ)) := by
    have ha : (∑ y, f t (e.k y)) = ∑ y, f t y := by
      apply Fintype.sum_of_injective e.k e.k.injective
      · intro y hy; simp [f,probe_off e z t hy]
      · intro y; rfl
    change (∑ y, f t y) = _
    rw [← ha]
    simp_rw [Fintype.sum_prod_type]
  have hc : (∑ k : Fin G, ∑ j : Fin s,
      Real.exp (g.val*(k.val:ℝ)) * (4*Xc z g i j*innerMix z g i k j)) =
      4 * triangle z g i := by
    rw [Finset.sum_comm,triangle,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [innerMix,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← unmix z g j c,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he,f,probe_score,probe_val]
  rw [← hc]
  exact Third.sum fun _ => Third.sum fun _ => third_signed _ _ _

theorem den_analytic (z : Data (Bank G s)) (i : Fin n) :
    AnalyticAt ℝ (fun t => den (probe e z t) i) 0 := by
  refine Finset.analyticAt_fun_sum Finset.univ fun j _ => analyticAt_rexp.comp ?_
  exact Finset.analyticAt_fun_sum Finset.univ fun u _ =>
    ((has_coord (A₂:=⊤) (A₃:=⊤) (marked e) (qPort i u)).analytic z).fun_mul
      ((has_coord (A₂:=⊤) (A₃:=⊤) (marked e) (kPort j u)).analytic z)

theorem third_att {H D : Layer (Bank G s)} (g : Fin G) (i : Fin s)
    (hh : Has (marked e) (linear _) H D (fun x => att x (e.q (g,i)))) :
    (fun z => triangle z g i) ∈ D := by
  let a := e.q (g,i)
  have hn (z : Data (Bank G s)) (t) : den (probe e z t) a ≠ 0 :=
    (positive (probe e z t) a).ne'
  apply Set.mem_of_eq_of_mem _ (D.smul_mem (den (marker e) a / 4) hh.three)
  funext z
  have h : Third (fun t => den (probe e z t) a * att (probe e z t) a) (4*triangle z g i) := by
    convert third_num e z g i using 1
    funext t
    exact mul_div_cancel₀ _ (hn z t)
  have he := h.cancel (den_analytic e z a) (hh.analytic z) (hn z 0)
  change triangle z g i = den (marker e) a / 4 * term 3 (fun t => att (probe e z t) a)
  have eq : probe e z 0 = marker e := by simp [probe,marked]
  rw [eq] at he
  linarith

end MatrixComplexity.Communication
