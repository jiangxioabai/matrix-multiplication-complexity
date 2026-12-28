import MatrixComplexityLean.HigherRestriction
import MatrixComplexityLean.CircuitGradientWork

/-! # Recovering all scores by polynomial differentiation -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


def scoreMap (x : Data (PVars n d)) := cp (fun i => x (.inl i))

theorem scalar_axis (x : Data (PVars n d)) (i : Triple n) (t : ℝ) :
    scalar (axis x (.inr i) t) = scalar x + t * scoreMap x i := by
  simp [scalar,axis,Pi.single_apply,mul_add,mul_ite,add_mul,ite_mul,Finset.sum_add_distrib,scoreMap,mul_comm]

theorem scalar_derivative (x : Data (PVars n d)) (i : Triple n) :
    HasDerivAt (fun t => scalar (axis x (.inr i) t)) (scoreMap x i) 0 := by
  simp_rw [scalar_axis]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (scoreMap x i)).const_add (scalar x))

theorem score_degree (i : Triple n) : LineDegree (fun x : Data (PVars n d) => scoreMap x i) 3 :=
  LineDegree.total Finset.univ _ fun u _ =>
    ((LineDegree.coord (.inl (.inl (i.1,u)) : PVars n d)).mul
      (LineDegree.coord (.inl (.inr (.inl (i.2.1,u)))))).mul
        (LineDegree.coord (.inl (.inr (.inr (i.2.2,u)))))

def scoresCost (n d s : ℕ) := gradCost 3 (n*d+(n*d+n*d)+n*(n*n)) (n*(n*n)) s

theorem scores_from_scalar (h : DF (fun (x : Data (PVars n d)) (_ : Unit) => scalar x) s) :
    DF (cp (n:=n) (d:=d)) (scoresCost n d s) := by
  have ht := df_polynomial_gradient (G:=scoreMap) h Sum.inr scalar_derivative score_degree
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at ht
  have h₀ : DF (fun x : Data (Tables n d) => Sum.elim x (fun _ : Triple n => (0:ℝ))) 0 := by
    apply alias_work
    rintro (i|i)
    · exact Or.inr ⟨i,fun _ => rfl⟩
    · exact Or.inl (fun _ => rfl)
  have hh := h₀.thenDo ht
  rw [zero_add] at hh
  exact hh

def baselineWork (n d : ℕ) := d*(n*n)+rectWork n d (n*n)

theorem baseline (n d : ℕ) : DF (cp (n:=n) (d:=d)) (baselineWork n d) := by
  have hk := df_op .mul
    (fun z : Fin d × Pair n => (.inr (.inl (z.2.1,z.1)) : Tables n d))
    (fun z => .inr (.inr (z.2.2,z.1)))
  have hw := (rectWork_spec n d (n*n)).call (I:=Fin n) (J:=Fin d) (K:=Pair n)
    (by simp) (by simp) (by simp) hk.keepInputs
    (fun i u => .inl (.inl (i,u))) (fun u jk => .inr (u,jk))
  simp only [Fintype.card_prod,Fintype.card_fin] at hw
  apply hw.congr
  intro x p
  simp only [Sum.elim_inl,Sum.elim_inr,ArithmeticFormula.Operation.value,mul_assoc,cp]

end MatrixComplexity.TensorAttention
