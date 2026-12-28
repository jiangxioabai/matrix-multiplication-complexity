import MatrixComplexityLean.TrafficKeep
import MatrixComplexityLean.TrafficReplay

/-! # Correct symbolic tangents including division and logarithm -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {Q : Task Y Z} {ρ : Data Y → Data X} {A : Finset (Scalar X)}
  {f g : Scalar X} {a b : Scalar X → Scalar Y} {U : Set (Data X)}
  {D : Scalar X → Scalar X → Scalar Y} {B : Set (Scalar X)}

def baseVal (ρ : Data Y → Data X) (f : Scalar X) : Scalar Y := f ∘ ρ
def stock (ρ : Data Y → Data X) (B : Set (Scalar X)) (D : Scalar X → Scalar X → Scalar Y)
    (i : Scalar X) := (baseVal ρ '' B) ∪ (fun f => D f i) '' B

def Tangent (Q : Task Y Z) (ρ : Data Y → Data X) (A : Finset (Scalar X))
    (f : Scalar X) (a : Scalar X → Scalar Y) :=
  ∀ z ∈ Q.domain, ∀ p : ℝ → Data X, p 0 = ρ z → ∀ w : Scalar X → ℝ,
    (∀ i ∈ A, HasDerivAt (fun t => i (p t)) (w i) 0) →
    HasDerivAt (fun t => f (p t)) (∑ i ∈ A, a i z * w i) 0

def Supplied (Q : Task Y Z) (ρ : Data Y → Data X) (A : Finset (Scalar X))
    (B : Set (Scalar X)) (D : Scalar X → Scalar X → Scalar Y)
    (f : Scalar X) (a : Scalar X → Scalar Y) :=
  Tangent Q ρ A f a ∧ ∀ i, Local Q (stock ρ B D i) 1 (baseVal ρ f) ∧
    Local Q (stock ρ B D i) 1 (a i)

theorem supplied (hd : ∀ g ∈ B, Tangent Q ρ A g (D g)) (hf : Available B f) :
    ∃ a, Supplied Q ρ A B D f a := by
  rcases hf with hf|⟨x,rfl⟩
  · exact ⟨_,hd _ hf,fun _ => ⟨Local.atom (Or.inl (Or.inl ⟨_,hf,rfl⟩)),
      Local.atom (Or.inl (Or.inr ⟨_,hf,rfl⟩))⟩⟩
  refine ⟨fun _ _ => 0,?_,fun _ => ⟨Local.literal x,Local.literal 0⟩⟩
  intro z _ p _ w _
  simpa using hasDerivAt_const (0:ℝ) x

theorem Tangent.add (hf : Tangent Q ρ A f a) (hg : Tangent Q ρ A g b) :
    Tangent Q ρ A (f+g) (a+b) := by
  intro z hz p hp w hw
  simpa [add_mul, Finset.sum_add_distrib] using! (hf z hz p hp w hw).add (hg z hz p hp w hw)

theorem Tangent.sub (hf : Tangent Q ρ A f a) (hg : Tangent Q ρ A g b) :
    Tangent Q ρ A (f-g) (a-b) := by
  intro z hz p hp w hw
  simpa [sub_mul, Finset.sum_sub_distrib] using! (hf z hz p hp w hw).sub (hg z hz p hp w hw)

theorem Tangent.mul (hf : Tangent Q ρ A f a) (hg : Tangent Q ρ A g b) :
    Tangent Q ρ A (f*g) (fun i => a i * baseVal ρ g + baseVal ρ f * b i) := by
  intro z hz p hp w hw
  have he := (hf z hz p hp w hw).mul (hg z hz p hp w hw)
  rw [hp,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib] at he
  convert he using 2
  simp [baseVal];ring

theorem Tangent.div (hf : Tangent Q ρ A f a) (hg : Tangent Q ρ A g b)
    (hn : ∀ z ∈ Q.domain, baseVal ρ g z ≠ 0) :
    Tangent Q ρ A (f/g) (fun i => (a i * baseVal ρ g - baseVal ρ f * b i) /
      (baseVal ρ g * baseVal ρ g)) := by
  intro z hz p hp w hw
  have he := (hf z hz p hp w hw).div (hg z hz p hp w hw)
    (show g (p 0) ≠ 0 by rw [hp];exact hn z hz)
  rw [hp,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div] at he
  convert he using 2
  simp [baseVal,sq];ring

theorem Tangent.exp (hf : Tangent Q ρ A f a) :
    Tangent Q ρ A (fun x => Real.exp (f x))
      (fun i => (fun z => Real.exp (baseVal ρ f z)) * a i) := by
  intro z hz p hp w hw
  simpa [hp,baseVal,Finset.mul_sum,mul_assoc] using! (hf z hz p hp w hw).exp

theorem Tangent.log (hf : Tangent Q ρ A f a) (hn : ∀ z ∈ Q.domain, 0 < baseVal ρ f z) :
    Tangent Q ρ A (fun x => Real.log (f x)) (fun i => a i / baseVal ρ f) := by
  intro z hz p hp w hw
  have he := (hf z hz p hp w hw).log (show f (p 0) ≠ 0 by rw [hp];exact (hn z hz).ne')
  rw [hp,Finset.sum_div] at he
  simpa [baseVal,div_mul_eq_mul_div] using he

theorem GateOp.tangent (hρ : MapsTo ρ Q.domain U)
    (hd : ∀ g ∈ B, Tangent Q ρ A g (D g)) (h : GateOp U B f) :
    ∃ a, Tangent Q ρ A f a ∧ ∀ i, Local Q (stock ρ B D i) 4 (baseVal ρ f) ∧
      Local Q (stock ρ B D i) 4 (a i) := by
  cases h with
  | copy h =>
    obtain ⟨a,ha,he⟩ := supplied hd h
    exact ⟨a,ha,fun i => ⟨(he i).1.space (by decide),(he i).2.space (by decide)⟩⟩
  | add h g =>
    obtain ⟨a,ha,he⟩ := supplied hd h
    obtain ⟨b,hb,hf⟩ := supplied hd g
    exact ⟨_,ha.add hb,fun i => ⟨((he i).1.add (hf i).1).space (by decide),
      ((he i).2.add (hf i).2).space (by decide)⟩⟩
  | sub h g =>
    obtain ⟨a,ha,he⟩ := supplied hd h
    obtain ⟨b,hb,hf⟩ := supplied hd g
    exact ⟨_,ha.sub hb,fun i => ⟨((he i).1.sub (hf i).1).space (by decide),
      ((he i).2.sub (hf i).2).space (by decide)⟩⟩
  | mul h g =>
    obtain ⟨a,ha,he⟩ := supplied hd h
    obtain ⟨b,hb,hf⟩ := supplied hd g
    exact ⟨_,ha.mul hb,fun i => ⟨((he i).1.mul (hf i).1).space (by decide),
      (((he i).2.mul (hf i).1).add ((he i).1.mul (hf i).2)).space (by decide)⟩⟩
  | @div f u h g k =>
    obtain ⟨a,ha,he⟩ := supplied hd h
    obtain ⟨b,hb,hf⟩ := supplied hd g
    have hn (z) (hz : z ∈ Q.domain) : baseVal ρ u z ≠ 0 := k _ (hρ hz)
    exact ⟨_,ha.div hb hn,fun i => ⟨((he i).1.div (hf i).1 hn).space (by decide),
      ((((he i).2.mul (hf i).1).sub ((he i).1.mul (hf i).2)).div ((hf i).1.mul (hf i).1)
        (fun z hz => mul_ne_zero (hn z hz) (hn z hz))).space (by decide)⟩⟩
  | exp h =>
    obtain ⟨a,ha,he⟩ := supplied hd h
    exact ⟨_,ha.exp,fun i => ⟨(he i).1.exp.space (by decide),
      ((he i).1.exp.mul (he i).2).space (by decide)⟩⟩
  | @log g h k =>
    obtain ⟨a,ha,he⟩ := supplied hd h
    have hn (z) (hz : z ∈ Q.domain) : 0 < baseVal ρ g z := k _ (hρ hz)
    exact ⟨_,ha.log hn,fun i => ⟨((he i).1.log hn).space (by decide),
      ((he i).2.div (he i).1 (fun z hz => (hn z hz).ne')).space (by decide)⟩⟩

end MatrixComplexity.Communication
