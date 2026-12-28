import MatrixComplexityLean.PrecisionArcs

/-! # Recovering complex matrix multiplication in the Zariski closure -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}

open RidgePrediction
namespace Hessian

abbrev Block (n m h : ℕ) := Rows n h × Rows m h

def embed [Zero K] (B : Rows n m → K) (z : Block n m h) :=
  if z.1.2=z.2.2 then B (z.1.1,z.2.1) else 0

def mm (n m h : ℕ) : Cube (Rows n m) (Rows n h) (Rows m h) ℂ :=
  fun e => if e.1.1=e.2.1.1 ∧ e.1.2=e.2.2.1 ∧ e.2.1.2=e.2.2.2 then 1 else 0

theorem independent_mm (b : Rows n m → ℂ) (D : Rows n m → Derivation ℚ ℂ ℂ)
    (hd : ∀ i j, D i (b j) = if i=j then 1 else 0) :
    (fun e => D e.1 (embed b e.2)) = mm n m h := by
  funext e
  by_cases h : e.2.1.2=e.2.2.2 <;> simp [mm,embed,h,hd,Prod.ext_iff]

theorem border_of_image {G : Graph (Rows n h) (Rows m h) l} (hg : Legal G s)
    (ar : Arcs)
    (hs : ∀ b : Rows n m → ℂ, InZariskiClosure (image G.out (6*s)) (embed b)) :
    Border (mm n m h) (12*s) := by
  obtain ⟨b,D,hd⟩ := independent_coordinates (Rows n m)
  obtain ⟨c,d,z,hc⟩ := ar (Fin (6*s)) (Block n m h)
    (fun j => (G.out j).poly (6*s)) (embed b) (hs b)
  let T (k : ℕ) := derivs D (supply (c k)) G.out
  have ht : Tendsto T atTop (𝓝 (mm n m h)) := by
    rw [← independent_mm b D hd]
    apply tendsto_pi_nhds.mpr
    intro i
    have he (k : ℕ) : (G.out i.2).ev (supply (c k)) = _ :=
      ((G.out i.2).poly_eval (c k)).symm.trans (hc k i.2)
    simp only [T,derivs,he]
    exact arc_limit (D i.1) _ (z i.2)
  intro p hp
  have he : Tendsto (fun k => MvPolynomial.eval (T k) p) atTop
      (𝓝 (MvPolynomial.eval (mm n m h) p)) := p.continuous_eval.continuousAt.tendsto.comp ht
  exact tendsto_nhds_unique he ((tendsto_const_nhds (x:=(0:ℂ))).congr
    (fun k => (hp _ (derivative_rank hg D (supply (c k)))).symm))

theorem naive (n m h : ℕ) : CoefficientRankAtMost (mm n m h) (n*m*h) := by
  refine ⟨Rows n m × Fin h,Finset.univ,
    fun t i => if i=t.1 then 1 else 0,
    fun t j => if j=(t.1.1,t.2) then 1 else 0,
    fun t k => if k=(t.1.2,t.2) then 1 else 0,by simp [Rows,mul_assoc],?_⟩
  rintro ⟨⟨i,j⟩,⟨i',l⟩,⟨j',l'⟩⟩
  simp [mm,Fintype.sum_prod_type,Prod.ext_iff,ite_and,ite_mul,mul_ite]
  <;> split_ifs <;> grind

def bound (n m h : ℕ) := sInf {r | Border (mm n m h) r}

theorem bound_le {r : ℕ} (hb : Border (mm n m h) r) : bound n m h ≤ r :=
  csInf_le (s:={k | Border (mm n m h) k}) (OrderBot.bddBelow _) hb

theorem bound_naive (n m h : ℕ) : bound n m h ≤ n*m*h :=
  bound_le (inZariskiClosure_of_mem (naive n m h))

theorem attained (n m h : ℕ) : Border (mm n m h) (bound n m h) :=
  csInf_mem (s:={k | Border (mm n m h) k}) ⟨_,inZariskiClosure_of_mem (naive n m h)⟩

end Hessian

end MatrixComplexity.AttentionPrecision
