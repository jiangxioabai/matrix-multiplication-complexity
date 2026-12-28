import MatrixComplexityLean.TopTournament
import MatrixComplexityLean.TopPerturb

/-! # Logarithmically many comparisons with a single tree on all real scores -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


variable {C n d : ℕ}

def extendedCost (C n d : ℕ) :=
  bits (n*n)*(rectWork n d n + 2*fast C (n*n)) +
    (rectWork n d n + 3*scaleCost C (n*n) + n*(n*14))

theorem extended_upper (hp : FastPowerSums C) (hd : FastHankel C) (n d : ℕ) [NeZero n] :
    Algorithm false univ (predict (r := n) (c := n) (d := d))
      (extendedCost C n d) (bits (n*n)) := by
  let S := table (r := n) (c := n) (d := d)
  have hs := score_table n n d
  unfold extendedCost
  conv => rhs; rw [← zero_add (bits (n*n))]
  apply binary_search (c := 0) (m := n*n) (s := rectWork n d n + 2*fast C (n*n))
    (fun x => distinct (S x)) (fun x _ => by simpa using distinct_le (S x))
  · intro k hk hm
    obtain ⟨v,hv,he⟩ := moment_circuit (I := Fin n × Fin n) hp hd hk (by simpa)
    simp only [Fintype.card_prod,Fintype.card_fin] at hv
    exact ⟨_,hs.thenDo (hv.view (fun _ : Unit => true)),fun x _ => (he (S x)).2.2⟩
  intro U _ k hk he
  by_cases hn : U.Nonempty
  · obtain ⟨x,hx⟩ := hn
    have h0 : 0 < k := by
      rw [← he x hx]
      exact Finset.card_pos.mpr (Finset.univ_nonempty.image _)
    obtain ⟨g,hg,h⟩ := fix_ties (r := n) (c := n) hp hd h0 hk
    apply Algorithm.output
    apply stage_of_computes
    apply (((hs.thenDo hg).asEAC U).compOn (winner_read (c := n) n)
      (fun x hx => (h _ (he x hx)).1)).congrOn
    intro x hx i
    rw [(h _ (he x hx)).2 i]
    rfl
  · intro l P ts
    exact Leaves.constant 0 (fun _ hx => (hn ⟨_,hx⟩).elim)

end MatrixComplexity.BatchedTop1
