import MatrixComplexityLean.TranscendentalWork

/-! # Value gradients and protocols with unrestricted forward storage -/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention

open CircuitWork ArithmeticInputCode MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler
open Set

variable {n d q : ℕ}

/- The parameter n counts the non-reference keys, so N = n+1.
The keys are indexed by feature first. This is a free input permutation. -/
abbrev Row (n : ℕ) := Fin (n+1)
abbrev Output (n : ℕ) := Row n × Fin n
abbrev XSide (n d : ℕ) := Row n × Fin d
abbrev YSide (n d : ℕ) := Fin d × Fin n
abbrev Raw (n d : ℕ) := XSide n d ⊕ (Fin d × Row n)
abbrev Arg (n d : ℕ) := Raw n d ⊕ Row n
abbrev Slots (n d q : ℕ) := Arg n d ⊕ Fin q

def raw (x : Data (Arg n d)) : Data (Raw n d) := fun a => x (.inl a)

def score (x : Data (Raw n d)) (i j : Row n) :=
  ∑ k : Fin d, x (.inl (i,k)) * x (.inr (k,j))

def delta (x : Data (Raw n d)) (i j : Row n) :=
  score x i j - score x i 0

def weight (x : Data (Raw n d)) (i j : Row n) := Real.exp (delta x i j)
def normRow (x : Data (Raw n d)) (i : Row n) := ∑ j, weight x i j
def prob (x : Data (Raw n d)) (i j : Row n) := weight x i j / normRow x i

theorem pos_norm (x : Data (Raw n d)) (i : Row n) : 0 < normRow x i :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

@[simp] theorem weight_ref (x : Data (Raw n d)) (i : Row n) : weight x i 0 = 1 := by
  simp [weight,delta]

theorem prob_is_softmax (x : Data (Raw n d)) (i j : Row n) :
    prob x i j = Real.exp (score x i j) / ∑ l, Real.exp (score x i l) := by
  simp only [prob,normRow,weight,delta,Real.exp_sub,← Finset.sum_div]
  exact div_div_div_cancel_right₀ (Real.exp_pos _).ne' _ _

def back (x : Data (Arg n d)) (j : Row n) :=
  ∑ i : Row n, x (.inr i) * prob (raw x) i j

def actual (c : Data (Raw n d) → Data (Fin q)) (x : Data (Arg n d)) :
    Data (Slots n d q) := Sum.elim x (c (raw x))

/-- Definition 2.1. Only the graph of the actual forward pass is tested. -/
structure Protocol (n d q : ℕ) where
  save : Code (Raw n d) (Fin q)
  load : Code (Slots n d q) (Row n)
  forward : ∀ x, save.RegularAt x
  regular : ∀ x, load.RegularAt (actual save.value x)
  correct : ∀ x, load.value (actual save.value x) = back x

abbrev Protocol.graph (P : Protocol n d q) := actual P.save.value
abbrev Protocol.work (P : Protocol n d q) := P.load.arithmeticCount
abbrev Protocol.trans (P : Protocol n d q) := transCount P.load.program

def Attained (n d M s t : ℕ) : Prop :=
  ∃ q ≤ M, ∃ P : Protocol n d q, P.work ≤ s ∧ P.trans ≤ t

def Cback (N d M : ℕ) := sInf {s : ℕ | ∃ t, Attained (N-1) d M s t}
def Ctrans (N d M : ℕ) := sInf {t : ℕ | ∃ s, Attained (N-1) d M s t}

theorem protocol_of_budgets {s t u v M : ℕ}
    {c : Data (Raw n d) → Data (Fin q)} (hq : q ≤ M)
    (hf : Budget univ c u v)
    {f : Data (Slots n d q) → Data (Row n)}
    (hb : Budget (range (actual c)) f s t)
    (hc : ∀ x, f (actual c x) = back x) : Attained n d M s t := by
  obtain ⟨save,_,_,hs⟩ := hf
  obtain ⟨load,hw,ht,hl⟩ := hb
  have he : save.value = c := funext fun x => (hs x trivial).2
  refine ⟨q,hq,⟨save,load,fun x => (hs x trivial).1,?_,?_⟩,hw,ht⟩
  · rw [he]
    exact fun x => (hl _ (mem_range_self x)).1
  · rw [he]
    exact fun x => (hl _ (mem_range_self x)).2.trans (hc x)

/-- A basis vector in the value-gradient input, with both matrices zero. -/
def test (d : ℕ) (i : Row n) : Data (Arg n d) :=
  Sum.elim 0 (fun a => if a = i then 1 else 0)

@[simp] theorem raw_test (i : Row n) : raw (test d i) = 0 := rfl
@[simp] theorem raw_zero : raw (0 : Data (Arg n d)) = 0 := rfl
@[simp] theorem score_zero (i j : Row n) : score (0 : Data (Raw n d)) i j = 0 := by
  simp [score]
@[simp] theorem weight_zero (i j : Row n) : weight (0 : Data (Raw n d)) i j = 1 := by
  simp [weight,delta]
@[simp] theorem norm_zero (i : Row n) : normRow (0 : Data (Raw n d)) i = (↑(n+1) : ℝ) := by
  simp [normRow,Row]
@[simp] theorem back_test (i j : Row n) : back (test d i) j = 1 / (↑(n+1) : ℝ) := by
  simp [back,prob,test,raw,ite_mul,weight,normRow,delta,score]
  <;> simp [Row]
@[simp] theorem back_zero (j : Row n) : back (0 : Data (Arg n d)) j = 0 := by
  simp [back]

end MatrixComplexity.MemoryRecomputationAttention
