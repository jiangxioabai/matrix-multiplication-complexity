import MatrixComplexityLean.TrafficMultiply

/-! # Scheduling the normalized exponential readout after the blocked product -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

open AttentionPrecision (Pair mean value att)
open PerExampleGradientClipping (wire_read)
variable [NeZero n]

theorem scalar_attention (hm : AdmissibleMemory M) :
    ComputesIO (attention n d M) ((rectWork n d n + 4*n*n+n)*3+n*2) := by
  simpa only [Fintype.card_fin] using Job.finish (q:=attention n d M)
    (show 0 < M from lt_of_lt_of_le (by decide : 0 < 2) hm)
    (spill_circuit hm (id : Data (Inputs n d) → Data (Inputs n d)) (AttentionPrecision.exact_work n d))

abbrev Scored (n : ℕ) := Fin n ⊕ Pair n
def fromScores (w : Data (Scored n)) (i : Fin n) :=
  mean (fun j => w (.inr (i,j))) (fun j => w (.inl j))

theorem after_scores (n : ℕ) [NeZero n] : EAC univ (fromScores (n:=n)) (4*n*n+n) := by
  let P := Scored n ⊕ Pair n
  let p (i j : Fin n) : P := .inr (i,j)
  have he := (Budget.exps univ (Sum.inr : Pair n → Scored n)).eac
  have ht := he.keepInputs.thenDo (((df_dot p (fun _ j => .inl (.inl j))).pair
    (df_total p)).asEAC univ)
  have hh := ht.quotients Sum.inl Sum.inr (fun x _ i => (Finset.sum_pos
    (s:=Finset.univ) (f:=fun j => Real.exp (x (.inr (i,j)))) (fun j _ => Real.exp_pos _)
    Finset.univ_nonempty).ne')
  simp only [Fintype.card_prod,Fintype.card_fin] at hh
  exact hh.mono (le_of_eq (by ring))

def scored (x : Data (Inputs n d)) : Data (Scored n) :=
  Sum.elim (value x) (fun ij => score x ij.1 ij.2)

theorem packed_attention (hn : n ≤ u*h) (hd : d ≤ v*h) (hm : blockMemory h ≤ M) :
    ComputesIO (attention n d M)
      (rectWork u v u * blockTransfers h + (4*n*n+n)*3 + n*2) := by
  have mh : AdmissibleMemory M := by unfold AdmissibleMemory;unfold blockMemory at hm;omega
  obtain ⟨a⟩ := packing hn
  obtain ⟨e⟩ := packing hd
  have hs := blocked (q:=attention n d M) (L:=fun x j i => x (qPort i j))
    (R:=fun x j k => x (kPort k j)) (fun _ _ => wire_read _) (fun _ _ => wire_read _) e a a hm
  have he : Job (attention n d M) (range coord) (ports scored)
      (rectWork u v u * blockTransfers h) := by
    apply hs.keep.relax Subset.rfl _ le_rfl
    rintro f ⟨i|i,rfl⟩
    · exact Or.inl ⟨vPort i,rfl⟩
    · exact Or.inr ⟨i,rfl⟩
  have h' := he.seq ((spill_circuit (q:=attention n d M) mh scored (after_scores n)).relax
    subset_union_right Subset.rfl le_rfl)
  simpa only [Fintype.card_fin] using Job.finish (q:=attention n d M)
    (show 0 < M from lt_of_lt_of_le (by decide : 0 < 2) mh) h'

end MatrixComplexity.Communication
