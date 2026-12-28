import MatrixComplexityLean.PolynomialMoments
import MatrixComplexityLean.PolynomialAttentionInterpolation

/-! # Derivatives with respect to query entries before assigning query rows -/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention.Multipoint

open CircuitWork Set JetCircuit

variable {N d r s k : ℕ}

def slopeRow (k : ℕ) (z : Data (Inputs N d)) (p : Rows N d) :=
  ∑ j, ((k+1:ℕ):ℝ) * (score z p.1 j)^k * z (kPort j p.2) * z (vPort j)

theorem slopeRow_derivative (k : ℕ) (z : Data (Inputs N d)) (p : Rows N d) :
    HasDerivAt (fun t => ∑ i, moment (k+1) (axis z (qPort p.1 p.2) t) i)
      (slopeRow k z p) 0 := by
  have e (i j : Fin N) (t : ℝ) :
      score (axis z (qPort p.1 p.2) t) i j =
        score z i j + t * (if i = p.1 then z (kPort j p.2) else 0) := by
    rcases p with ⟨a,b⟩
    by_cases hi : i = a
    · simp [score,axis,qPort,kPort,Pi.single_apply,hi,add_mul,Finset.sum_add_distrib,
        ite_mul,mul_ite]
    · simp [score,axis,qPort,kPort,Pi.single_apply,hi]
  let D (i : Fin N) := if i = p.1 then slopeRow k z p else 0
  have hi (i : Fin N) :
      HasDerivAt (fun t => moment (k+1) (axis z (qPort p.1 p.2) t) i) (D i) 0 := by
    have hv (j : Fin N) (t : ℝ) :
        axis z (qPort p.1 p.2) t (vPort j) = z (vPort j) := by
      simp [axis,qPort,vPort,Pi.single_apply]
    simp only [moment,e,hv]
    by_cases h : i = p.1
    · simp only [D,h,if_true,slopeRow]
      apply HasDerivAt.fun_sum
      intro j _
      simpa [mul_assoc] using
        (((((hasDerivAt_id' (0:ℝ)).mul_const (z (kPort j p.2))).const_add
          (score z p.1 j)).pow (k+1)).mul_const (z (vPort j)))
    · simp only [D,h,if_false,mul_zero,add_zero]
      exact hasDerivAt_const _ _
  simpa only [D,Finset.sum_ite_eq',Finset.mem_univ,if_true] using
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)

def queryFactor (r : ℕ) := 2 + jetCost (2*r+2) * (2*(5*(kernelFactor r+2)+3)+2) + 2*(2*r+3)

theorem slopeDegree (hk : k+1 ≤ r) (p : Rows N d) :
    LineDegree (fun z => slopeRow k z p) (2*r+2) := by
    apply LineDegree.total Finset.univ (fun j (z : Data (Inputs N d)) =>
      ((k+1:ℕ):ℝ) * (score z p.1 j)^k * z (kPort j p.2) * z (vPort j))
    intro j _
    exact ((((LineDegree.const ((k+1:ℕ):ℝ)).mul ((score_degree (d := d) p.1 j).pow k)).mul
      (LineDegree.coord _)).mul (LineDegree.coord _)).mono (by omega)

theorem slopeCost (hf : 2*(N*d)+N ≤ 2*s) (hN : 2 ≤ N) (r : ℕ) :
    gradCost (2*r+2) (Fintype.card (Inputs N d)) (Fintype.card (Rows N d))
      (kernelFactor r * s + N) ≤ queryFactor r * s := by
  unfold queryFactor
  refine gradCost_scale (a := 2) (b := 2) (c := kernelFactor r+2)
    (s := s) (n := Fintype.card (Inputs N d)) (m := Fintype.card (Rows N d))
    (w := kernelFactor r*s + N) ?_ ?_ ?_ ?_ (2*r+2)
  · simpa [Inputs,Rows,two_mul] using hf
  · simp only [Rows,Fintype.card_prod,Fintype.card_fin]; omega
  · rw [Nat.add_mul]; omega
  · omega

theorem all_query_gradients {U : Set (Data (Inputs N d))} (hN : 2 ≤ N)
    (hr : Even r) (hr' : 1 ≤ r) (ho : IsOpen U) (hu : U.Nonempty)
    (hc : EAC U (attention N d r) s) (hk : k+1 ≤ r) :
    DF (slopeRow (N := N) (d := d) k) (queryFactor r*s) := by
  have h := local_kernel hN hr hr' ho hu hc (Polynomial.X^(k+1)) (by simpa using hk)
  have H : DF (fun (z : Data (Inputs N d)) (_ : Unit) => ∑ i, moment (k+1) z i)
      (kernelFactor r * s + N) := by
    have h' := h.thenDo (df_total (fun (_ : Unit) (i : Fin N) => i))
    rw [Fintype.card_fin,Fintype.card_unit,one_mul] at h'
    apply h'.congr
    intro z i
    simp [moment,readout]
  obtain ⟨x,hx⟩ := hu
  have hf := attention_fanin hN hr hr' (ho.mem_nhds hx) hc
  exact (df_polynomial_gradient (J := Rows N d) (G := slopeRow k) H (fun p => qPort p.1 p.2)
    (slopeRow_derivative k) (slopeDegree hk)).mono (slopeCost hf hN r)

end MatrixComplexity.ExactPolynomialAttention.Multipoint
