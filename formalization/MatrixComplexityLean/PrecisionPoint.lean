import MatrixComplexityLean.PrecisionGrid

/-! # One common point for all mixed partial derivatives -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


namespace Oscillation

variable {L L' : List Fn} {f g : Fn} {U : Set ℝ}

variable [Fintype X] [DecidableEq X] {x : Data X} {F G : Data X → ℝ} {V : Set (Data X)}


theorem Partial.work {q : X} (h : Partial V F G q) (hv : V.Nonempty) (ho : IsOpen V)
    (he : EAC V (fun y (_ : Unit) => F y) s) :
    EAC V (fun y (_ : Unit) => G y) (10*s+7) := by
  exact (eac_gradient_work (G:=fun y (_ : Unit) => G y) hv he (fun _ => q)
    (fun y hy _ => h y hy) ho).mono (by simp; omega)

def width (c s : ℕ) := c*(3*(crossings (100*s+77)+1))

theorem point (kh : Khovanskii) [Fintype I] {u v : I → X}
    (H D : I → Data X → ℝ) (ho : IsOpen V)
    (hf : EAC V (fun y (_ : Unit) => F y) s)
    (h1 : ∀ i, Partial V F (H i) (u i)) (h2 : ∀ i, Partial V (H i) (D i) (v i))
    (he : 0 < η) (ha : 0 < ε) (hw : width (Fintype.card I) s ≤ r)
    (hb : Metric.ball x (endPoint r η) ⊆ V) (hm : ∀ y ∈ V, |F y| ≤ ε) :
    ∃ y ∈ Metric.ball x (endPoint r η), ∀ i, |D i y| ≤ 16*ε/η^2 := by
  classical
  have hv : V.Nonempty := ⟨x,hb (Metric.mem_ball_self (by unfold endPoint; positivity))⟩
  let T := 100*s+77
  let B (i : I) := bad (fun z : Nodes X r => D i (node x η z)) (4*(4*ε/η)/η)
  let C := Fintype.card (Nodes X r)
  have h0 : count x r η ε F = 0 := by
    apply Finset.card_eq_zero.mpr
    exact Finset.filter_eq_empty_iff.mpr fun z _ => not_lt.mpr (hm _ (hb (node_in he z)))
  have hbad (i) : (B i).card * (r+1) ≤ C * (3*(crossings T+1)) := by
    have hH := (h1 i).work hv ho hf
    have hD := (h2 i).work hv ho hH
    have a := count_step kh he ha hb (h1 i) (hH.mono (t:=T) (by unfold T; omega))
    rw [h0] at a
    have b := count_step kh he (show 0 < 4*ε/η by positivity) hb (h2 i)
      (hD.mono (t:=T) (by unfold T; omega))
    rw [mul_left_comm C 3]
    unfold C B
    unfold count at a b
    omega
  have hsum : (Finset.univ.biUnion B).card * (r+1) ≤ C*r := by
    calc
      _ ≤ (∑ i, (B i).card) * (r+1) := Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ ≤ ∑ _ : I, C * (3*(crossings T+1)) := by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => hbad i
      _ = C * width (Fintype.card I) s := by
        rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_left_comm]
        rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hw
  have hlt : (Finset.univ.biUnion B).card < (Finset.univ : Finset (Nodes X r)).card := by
    rw [Finset.card_univ]
    have hc : 0 < C := Fintype.card_pos
    exact lt_of_mul_lt_mul_right (hsum.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self r) hc))
      (Nat.zero_le _)
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨_,node_in he z,fun i => ?_⟩
  have hn : z ∉ B i := fun h => hz (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
  have hh : |D i (node x η z)| ≤ 4*(4*ε/η)/η := not_lt.mp fun h =>
    hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  exact hh.trans (by field_simp; linarith)

end Oscillation

end MatrixComplexity.AttentionPrecision
