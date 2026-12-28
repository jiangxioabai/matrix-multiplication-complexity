import MatrixComplexityLean.HigherMixed

/-! # Unnormalized tail trace from two local probes -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


def H (x : Data (Input (m+1) d)) : ℝ := ∑ i, strassenTailRow (Q x) (K₁ x) (K₂ x) i

theorem trace_work {U : Set (Data (Input (m+1) d))} (ho : IsOpen U)
    (hu : U.Nonempty) (hc : EAC U (attention .strassen) s) :
    ∃ V : Set (Data (Input (m+1) d)), IsOpen V ∧ IsPreconnected V ∧ V.Nonempty ∧
      EAC V (fun x (_ : Unit) => H x) (6*s+18*(m+1)) := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨V,hv,hxv,ha⟩ := mixed_pair (anchorDirection m) (anchorDirection m) ho hx hc
  obtain ⟨W,hw,hxw,hb⟩ := mixed_pair (tailDirection m) (tailDirection m) ho hx hc
  obtain ⟨T,hT,ht,hp,hne⟩ := subdomain (hv.inter hw) ⟨x,hxv,hxw⟩
  have hp' := (hb.restrict (hT.trans inter_subset_right)).pair (ha.restrict (hT.trans inter_subset_left))
  let G := {y : Data (Fin (m+1) ⊕ Fin (m+1)) | ∀ i, y (.inr i) ≠ 0}
  have hdiv := (Budget.divide (U:=G) (Sum.inl : Fin (m+1) → Fin (m+1) ⊕ Fin (m+1))
    Sum.inr (fun _ h => h)).eac
  have hq := hp'.compOn hdiv (fun y _ i =>
    (strassenAnchor_tail_ratio (Q y) (K₁ y) (K₂ y) i).2.2.1.ne')
  have h := hq.thenDo ((df_total (fun (_:Unit) (i : Fin (m+1)) => i)).asEAC univ)
  simp only [Fintype.card_fin,Fintype.card_unit,one_mul] at h
  refine ⟨T,ht,hp,hne,(h.mono (by omega : _ ≤ 6*s+18*(m+1))).congr ?_⟩
  intro y _
  exact Finset.sum_congr rfl fun i _ => (strassenAnchor_tail_ratio (Q y) (K₁ y) (K₂ y) i).2.2.2

theorem trace_sum (x : Data (Input (m+1) d)) : H x =
    ∑ i : Fin (m+1), ∑ j : Fin m, ∑ k : Fin m,
      Real.exp (ga (i,j) x) * Real.exp (gb (j,k) x) * Real.exp (gc (i,k) x) := rfl

end MatrixComplexity.TensorAttention
