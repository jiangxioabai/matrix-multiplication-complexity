import MatrixComplexityLean.PrecisionCoordinates
import MatrixComplexityLean.PrecisionRank
import MatrixComplexityLean.RidgeFinite

/-! # From the closure of a polynomial image to a differential border bound -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


open RidgePrediction
namespace Hessian
variable {p : ℕ}
open MvPolynomial

/-- The Laurent polynomial criterion for membership in the closure of
a polynomial image, restricted to reciprocal positive-integer arguments.
No bound on pole orders or on the degree of the output arc is needed. -/
def Arcs : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] (P : B → MvPolynomial A ℂ) (x : B → ℂ),
    InZariskiClosure (Set.range fun u : A → ℂ => fun i => eval u (P i)) x →
    ∃ (c : ℕ → A → ℂ) (d : ℕ) (z : B → Fin d → ℂ), ∀ n : ℕ, ∀ i,
      eval (c n) (P i) = x i + (n+1:ℂ)⁻¹ * ∑ j, z i j * ((n+1:ℂ)⁻¹)^j.val

def Formula.poly (p : ℕ) : Formula → MvPolynomial (Fin p) ℂ
  | .zero => 0
  | .one => 1
  | .slot i => if h : i < p then MvPolynomial.X ⟨i,h⟩ else 0
  | .add a b => a.poly p + b.poly p
  | .mul a b => a.poly p * b.poly p

def supply (c : Fin p → ℂ) (i : ℕ) := if h : i < p then c ⟨i,h⟩ else 0

theorem Formula.poly_eval (f : Formula) (c : Fin p → ℂ) :
    eval c (f.poly p) = f.ev (supply c) := by
  induction f with
  | zero | one => simp [poly,ev]
  | slot i => by_cases h : i < p <;> simp [poly,ev,supply,h]
  | add a b ha hb | mul a b ha hb => simp [poly,ev,ha,hb]

theorem Formula.poly_degree (f : Formula) (p : ℕ) : (f.poly p).totalDegree ≤ f.wt := by
  induction f with
  | zero | one => simp [poly,wt]
  | slot i => by_cases h : i < p <;> simp [poly,wt,h]
  | add a b ha hb =>
    rw [poly,wt]
    exact (totalDegree_add _ _).trans ((max_le_max ha hb).trans (Nat.le_succ _))
  | mul a b ha hb =>
    rw [poly,wt]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add ha hb)

def image (f : Grid I J) (p : ℕ) :=
  Set.range fun u : Fin p → ℂ => fun z => eval u ((f z).poly p)

theorem in_image {f : Grid I J} (hf : ∀ z, (f z).vars ≤ p) (c : ℕ → ℝ) :
    (fun z => (((f z).ev c : ℝ) : ℂ)) ∈ image f p := by
  refine ⟨fun i => c i.val,?_⟩
  funext z
  dsimp only
  rw [Formula.poly_eval]
  have h : (f z).ev (supply (p:=p) fun i => (c i.val:ℂ)) = (f z).ev (fun i => (c i:ℂ)) :=
    Formula.ev_ext fun i hi => dif_pos (hi.trans_le (hf z))
  rw [h]
  generalize f z = g
  induction g <;> simp_all only [Formula.ev,Complex.ofReal_zero,Complex.ofReal_one,
    Complex.ofReal_add,Complex.ofReal_mul]

theorem arc_limit (D : Derivation ℚ ℂ ℂ) (x : ℂ) (z : Fin d → ℂ) :
    Tendsto (fun n : ℕ => D (x + (n+1:ℂ)⁻¹ * ∑ j, z j * ((n+1:ℂ)⁻¹)^j.val))
      atTop (𝓝 (D x)) := by
  have hc (n : ℕ) : D ((n+1:ℂ)⁻¹) = 0 := by simp [D.leibniz_inv]
  have hd (n j : ℕ) : D (((n+1:ℂ)⁻¹)^j) = 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,D.leibniz,ih,hc,smul_zero,smul_zero,add_zero]
  have hl : Tendsto (fun n : ℕ => (n+1:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  simp only [map_add,D.leibniz,hc,hd,map_sum,smul_zero,zero_add,add_zero,smul_eq_mul]
  have hm := hl.mul (tendsto_finset_sum Finset.univ (fun j _ =>
    (hl.pow (j:Fin d).val).mul (tendsto_const_nhds (x:=D (z j)))))
  simpa using (tendsto_const_nhds (x:=D x)).add hm

end Hessian

end MatrixComplexity.AttentionPrecision
