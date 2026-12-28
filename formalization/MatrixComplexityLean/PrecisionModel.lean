import MatrixComplexityLean.PrecisionRow
import MatrixComplexityLean.WeightedProductWork
import MatrixComplexityLean.CircuitQuotient

/-! # Admissible programs, exact scores and the two minima -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


variable {D : Set (Data (Inputs n d))} [NeZero n]

abbrev Pair (n : ℕ) := Fin n × Fin n

theorem readout {f : Data (Inputs n d) → Data (Pair n)} (hf : EAC D f s) :
    EAC D (fun x i => mean (fun j => f x (i,j)) (value x)) (s+4*n*n+n) := by
  let P := Inputs n d ⊕ Pair n
  let p (i j : Fin n) : P := .inr (i,j)
  have he := hf.thenDo (Budget.exps univ (id : Pair n → Pair n)).eac
  have ht := he.keepInputs.thenDo (((df_dot p (fun _ j => .inl (vPort j))).pair
    (df_total p)).asEAC univ)
  have hh := ht.quotients Sum.inl Sum.inr (fun x _ i => (Finset.sum_pos
    (s:=Finset.univ) (f:=fun j => Real.exp (f x (i,j))) (fun j _ => Real.exp_pos _) Finset.univ_nonempty).ne')
  simp only [Fintype.card_prod,Fintype.card_fin] at hh
  exact hh.mono (le_of_eq (by ring))

theorem exact_work (n d : ℕ) [NeZero n] :
    EAC univ (att (n:=n) (d:=d)) (rectWork n d n + 4*n*n+n) := by
  have hf := (rectWork_spec n d n).call (I:=Fin n) (J:=Fin d) (K:=Fin n)
    (by simp) (by simp) (by simp) (read true univ (id : Inputs n d → Inputs n d))
    qPort (fun u j => kPort j u)
  rw [zero_add] at hf
  exact readout (hf.asEAC univ)

theorem exact_approx (D : Set (Data (Inputs n d))) (he : 0 ≤ ε) :
    Approximates D ε (rectWork n d n + 4*n*n+n) :=
  ⟨att,(exact_work _ _).restrict (subset_univ _),fun x _ i => by simpa⟩

theorem cost_spec (D : Set (Data (Inputs n d))) (he : 0 ≤ ε) :
    Approximates D ε (cost D ε) :=
  csInf_mem (s:={s | Approximates D ε s}) ⟨_,exact_approx D he⟩

theorem border_spec (D : Set (Data (Inputs n d))) :
    ∀ ε, 0 < ε → Approximates D ε (border D) :=
  csInf_mem (s:={s | ∀ ε : ℝ, 0 < ε → Approximates D ε s})
    ⟨_,fun _ he => exact_approx D he.le⟩

theorem Approximates.bound (h : Approximates D ε s) : cost D ε ≤ s :=
  csInf_le (s:={t | Approximates D ε t}) (OrderBot.bddBelow _) h

theorem border_le (D : Set (Data (Inputs n d))) : border D ≤ rectWork n d n + 4*n*n+n :=
  csInf_le (s:={s | ∀ ε : ℝ, 0 < ε → Approximates D ε s}) (OrderBot.bddBelow _)
    (fun _ he => exact_approx D he.le)

theorem cost_le_border (D : Set (Data (Inputs n d))) (he : 0 < ε) : cost D ε ≤ border D :=
  (border_spec D _ he).bound

theorem border_eventually (D : Set (Data (Inputs n d))) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε ≤ η → cost D ε = border D := by
  by_cases h : border D = 0
  · exact ⟨1,zero_lt_one,fun _ he _ => le_antisymm (cost_le_border D he) (by omega)⟩
  by_contra! hn
  apply Nat.not_succ_le_self (border D-1)
  suffices border D ≤ border D-1 by omega
  apply csInf_le (s:={s | ∀ ε : ℝ, 0 < ε → Approximates D ε s}) (OrderBot.bddBelow _)
  intro η hη
  obtain ⟨ε,he,hu,hne⟩ := hn η hη
  obtain ⟨f,hf,hg⟩ := cost_spec D he.le
  have := cost_le_border D he
  exact ⟨f,hf.mono (by omega),fun x hx i => (hg x hx i).trans hu⟩

end MatrixComplexity.AttentionPrecision
