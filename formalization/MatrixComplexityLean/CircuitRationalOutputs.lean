import MatrixComplexityLean.TranscendentalWork

/-! # Postprocessing with no additional exponential or logarithm gates -/

noncomputable section

namespace MatrixComplexity.CircuitWork

open Set ArithmeticFormula MatrixProductVerification.ReverseCompiler

variable {I J K : Type} [Fintype I] {U : Set (Data I)} {V : Set (Data J)}
  {f : Data I → Data J} {g : Data J → Data K} {a b : ℕ}

theorem TC.restrict {W : Set (Data I)} (hf : TC U f a) (hw : W ⊆ U) : TC W f a :=
  hf.imp fun _ h => h.restrict hw

theorem TC.congrOn {f' : Data I → Data J} (hf : TC U f a)
    (h : ∀ x ∈ U, ∀ j, f x j = f' x j) : TC U f' a :=
  hf.imp fun _ hf => hf.congrOn h

theorem TC.compOn (hf : TC U f a) (hg : TC V g b) (hm : MapsTo f U V) :
    TC U (fun x => g (f x)) (a+b) := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  exact ⟨s+t,hs.compOn ht hm⟩

/-- One scalar rational readout on a specified domain. -/
def RationalOutput (U : Set (Data I)) (p : Data I → ℝ) : Prop :=
  TC U (fun x (_ : Unit) => p x) 0

variable {p q : Data I → ℝ}

theorem RationalOutput.const (U : Set (Data I)) (c : ℝ) :
    RationalOutput U (fun _ => c) :=
  ⟨_,Budget.of_df (df_formula (fun _ : Unit => Formula.scalar (I:=I) c)) U⟩

theorem RationalOutput.coord (U : Set (Data I)) (i : I) :
    RationalOutput U (fun x => x i) := ⟨0,Budget.read U (fun _ => i)⟩

theorem RationalOutput.op (hp : RationalOutput U p) (hq : RationalOutput U q) (o : Operation) :
    RationalOutput U (fun x => o.value (p x) (q x)) := by
  obtain ⟨s,hs⟩ := hp
  obtain ⟨t,ht⟩ := hq
  exact ⟨_,(hs.pair ht).thenDF (df_op o (fun _ => Sum.inl ()) (fun _ => Sum.inr ()))⟩

theorem RationalOutput.add (hp : RationalOutput U p) (hq : RationalOutput U q) :
    RationalOutput U (fun x => p x + q x) := hp.op hq .add

theorem RationalOutput.sub (hp : RationalOutput U p) (hq : RationalOutput U q) :
    RationalOutput U (fun x => p x - q x) := hp.op hq .sub

theorem RationalOutput.mul (hp : RationalOutput U p) (hq : RationalOutput U q) :
    RationalOutput U (fun x => p x * q x) := hp.op hq .mul

theorem RationalOutput.div (hp : RationalOutput U p) (hq : RationalOutput U q)
    (hn : ∀ x ∈ U, q x ≠ 0) : RationalOutput U (fun x => p x / q x) := by
  obtain ⟨s,hs⟩ := hp
  obtain ⟨t,ht⟩ := hq
  let V := {y : Data (Unit ⊕ Unit) | y (.inr ()) ≠ 0}
  exact ⟨_,(hs.pair ht).compOn
    (Budget.divide (U:=V) (fun _ => .inl ()) (fun _ => .inr ()) (fun _ hy _ => hy))
    (fun x hx => hn x hx)⟩

theorem RationalOutput.pow (hp : RationalOutput U p) (n : ℕ) :
    RationalOutput U (fun x => (p x)^n) := by
  induction n with
  | zero => simpa using RationalOutput.const U 1
  | succ n ih => simpa only [pow_succ] using ih.mul hp

theorem RationalOutput.prod {ι : Type} {p : ι → Data I → ℝ} (hp : ∀ i, RationalOutput U (p i))
    (s : Finset ι) : RationalOutput U (fun x => ∏ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RationalOutput.const U 1
  | insert i s h ih => simpa only [Finset.prod_insert h] using (hp i).mul ih

theorem RationalOutput.sum {ι : Type} {p : ι → Data I → ℝ} (hp : ∀ i, RationalOutput U (p i))
    (s : Finset ι) : RationalOutput U (fun x => ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RationalOutput.const U 0
  | insert i s h ih => simpa only [Finset.sum_insert h] using (hp i).add ih

theorem tc_rational [Fintype J] (h : ∀ j, RationalOutput U (fun x => f x j)) :
    TC U f 0 := by
  unfold RationalOutput TC at h
  choose s hs using h
  have H := Budget.family f (fun j => (hs j).mono
    (Finset.single_le_sum (f:=s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) le_rfl)
  rw [Nat.mul_zero] at H
  exact ⟨_,H⟩

theorem tc_exps [Fintype J] (h : TC U f a) :
    TC U (fun x j => Real.exp (f x j)) (a+Fintype.card J) := by
  obtain ⟨s,hs⟩ := h
  exact ⟨_,hs.thenDo (Budget.exps univ (id : J → J))⟩

theorem tc_lower_of_source {m : ℕ}
    (hu : U.Nonempty)
    (h : ∀ (s : ℕ) (P : MatrixProductVerification.ReverseCompiler.Source I s) (out : J → Fin s),
      (∀ x ∈ U, P.toProgram.StandardRegularAt x) →
      (∀ x ∈ U, ∀ i, P.toProgram.eval x (out i) = f x i) →
      m ≤ (PreprocessedAttention.expLogTracePorts P).length)
    (ht : TC U f a) : m ≤ a := by
  obtain ⟨s,c,_,hc,he⟩ := ht
  obtain ⟨x,hx⟩ := hu
  obtain ⟨P,hP⟩ := exists_source_of_standardRegularAt c.program x (he x hx).1
  rw [← hP,transCount_source] at hc
  apply le_trans _ hc
  apply h _ P c.port
  · intro z hz; rw [hP]; exact (he z hz).1
  · intro z hz i; rw [hP]; exact congrFun (he z hz).2 i

end MatrixComplexity.CircuitWork
