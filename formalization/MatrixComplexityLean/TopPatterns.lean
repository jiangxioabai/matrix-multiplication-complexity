import MatrixComplexityLean.TopReadSigns

/-! # Quadratic sign conditions for arbitrary challenge pairs -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


/-- A loose degree-two specialization of the Alon sign-pattern bound,
including zeros. It applies to arbitrary real quadratic polynomials. -/
def AlonSignConditions :=
  ∀ (X I : Type) [Fintype X] [Fintype I] (p : I → MvPolynomial X ℝ),
    (∀ i, (p i).totalDegree ≤ 2) →
    ∃ S : Finset (I → Ordering), S.card ≤ (64 * (Fintype.card I+1)) ^ Fintype.card X ∧
      ∀ x : Data X, (fun i => sign (MvPolynomial.eval x (p i))) ∈ S

variable {n d : ℕ}

abbrev Pairs (n : ℕ) := Fin n → Fin n → Fin n

def scoreDifference (u v : Pairs n) (x : Data (Batch n n d)) (p : Fin n × Fin n) :=
  similarity x p.1 (u p.1 p.2) - similarity x p.1 (v p.1 p.2)

def polyScore (d : ℕ) (i j : Fin n) : MvPolynomial (Batch n n d) ℝ :=
  ∑ k, MvPolynomial.X (.inl (i,k)) * MvPolynomial.X (.inr (j,k))

theorem polyScore_quad (d : ℕ) (i j : Fin n) : (polyScore d i j).totalDegree ≤ 2 := by
  apply (MvPolynomial.totalDegree_finsetSum ..).trans
  apply Finset.sup_le
  intro k _
  exact (MvPolynomial.totalDegree_mul ..).trans (by simp)

def infoBits (n d : ℕ) := (6+2*bits n)*(n*d+n*d)*2+1

theorem patterns (alon : AlonSignConditions) (u v : Pairs n) (d : ℕ) :
    ∃ S : Finset ((Fin n × Fin n) → Ordering), S.card ^ 2 < 2 ^ infoBits n d ∧
      ∀ x : Data (Batch n n d), sign ∘ scoreDifference u v x ∈ S := by
  let p (q : Fin n × Fin n) := polyScore d q.1 (u q.1 q.2) - polyScore d q.1 (v q.1 q.2)
  have hp (i) : (p i).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub ..).trans (max_le (polyScore_quad ..) (polyScore_quad ..))
  obtain ⟨S,hs,h⟩ := alon _ _ p hp
  refine ⟨S,?_,fun x => ?_⟩
  · simp only [Batch,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at hs
    have he : 64 * (n*n+1) ≤ 2^(6+2*bits n) := by
      rw [pow_add,two_mul,pow_add]
      have := bits_cap n
      norm_num
      nlinarith
    unfold infoBits
    apply lt_of_le_of_lt (Nat.pow_le_pow_left
      (hs.trans (Nat.pow_le_pow_left he _)) 2)
    rw [← pow_mul,← pow_mul,← mul_assoc]
    exact pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)
  · simpa [Function.comp_def,scoreDifference,p,polyScore,similarity] using h x

theorem diff_cost (u v : Pairs n) (d : ℕ) :
    DF (scoreDifference (d := d) u v) (rectWork n d n + n*n) := by
  have h := (score_table n n d).thenDo (df_op .sub
    (fun q : Fin n × Fin n => (q.1,u q.1 q.2)) (fun q => (q.1,v q.1 q.2)))
  simpa using! h

end MatrixComplexity.BatchedTop1
