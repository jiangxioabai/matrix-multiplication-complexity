import MatrixComplexityLean.PrecisionSpectral

/-! # Finite-accuracy transfer to attention on the full cube -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


def wires : Two n → Inputs n n
  | .inl p => qPort p.1 p.2
  | .inr p => kPort p.2 p.1

def scaleInput (x : Data (Inputs n n)) (z : Two n) := (2*(n:ℝ))⁻¹ * x (wires z)
def rescale (n : ℕ) := (2*(n:ℝ))^2

theorem in_balls (hn : 0 < n) {x : Data (Inputs n n)} (hx : x ∈ cube _) :
    scaleInput x ∈ balls n :=
  ⟨unit_of_entries hn (fun z => x (wires (.inl z))) (fun _ => hx _),
    unit_of_entries hn (fun z => x (wires (.inr z))) (fun _ => hx _)⟩

theorem product_score (hn : 0 < n) (x : Data (Inputs n n)) (z : Pair n) :
    rescale n * product (scaleInput x) z = score x z.1 z.2 := by
  rw [product,score,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [rescale,scaleInput,wires]
  field_simp

theorem score_accuracy (hn : 0 < n) {x : Data (Inputs n n)} {A : Data (Pair n)}
    (h : OpBound (A - product (scaleInput x)) (ε/rescale n)) (z : Pair n) :
    |rescale n * A z - score x z.1 z.2| ≤ ε := by
  have hr : 0 < rescale n := by unfold rescale; positivity
  rw [← product_score hn x z,← mul_sub,abs_mul,abs_of_pos hr,mul_comm]
  exact (le_div_iff₀ hr).mp (h.entry z)

theorem transfer (hn : 2 ≤ n) (he : 0 < ε)
    {f : Data (Two n) → Data (Pair n)} (hc : EAC (balls n) f s)
    (ha : ∀ x ∈ balls n, OpBound (f x - product x) (ε/rescale n)) :
    cost (cube (Inputs n n)) ε ≤ s + 8*n^2 := by
  have hn' : 0 < n := by omega
  letI : NeZero n := ⟨hn'.ne'⟩
  have hp := (df_scale (fun _ => (2*(n:ℝ))⁻¹) (wires (n:=n))).asEAC (cube _)
  have hq := hp.compOn hc (fun _ hx => in_balls hn' hx)
  have ht := hq.thenDo ((df_scale (fun _ => rescale n) (id : Pair n → Pair n)).asEAC univ)
  have hb := readout ht
  apply Approximates.bound
  refine ⟨_,hb.mono ?_,?_⟩
  · simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    nlinarith
  · intro x hx i
    exact stable _ _ _ he.le (fun j => hx (vPort j)) (fun j =>
      score_accuracy hn' (ha _ (in_balls hn' hx)) (i,j))

def precisionBits (n : ℕ) (ε : ℝ) := bits n (ε/rescale n)

theorem cube_upper (q : Q19 b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      (cost (cube (Inputs n n)) ε:ℝ) ≤ C * productBill b n (precisionBits n ε) + 8*n^2 := by
  obtain ⟨C,hC,h⟩ := theorem_3_2 q
  refine ⟨C,hC,?_⟩
  intro n hn ε hp hu
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 1 ≤ rescale n := by unfold rescale; nlinarith
  have hr' : 0 < rescale n := zero_lt_one.trans_le hr
  obtain ⟨c,U,_,hU,hc,_,hs,ha⟩ := h n hn _ (div_pos hp hr')
    ((div_lt_one hr').mpr (hu.trans_le hr))
  have hh : EAC (balls n) c.value c.arithmeticCount :=
    ⟨c,le_rfl,by simp,fun x hx => ⟨hc x (hU hx),rfl⟩⟩
  have hw := Nat.cast_le (α:=ℝ) |>.mpr (transfer hn hp hh ha)
  push_cast at hw
  exact hw.trans (by unfold precisionBits; linarith)

end MatrixComplexity.AttentionPrecision
