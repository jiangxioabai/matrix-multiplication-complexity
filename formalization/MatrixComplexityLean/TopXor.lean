import MatrixComplexityLean.TopHash
import MatrixComplexityLean.CircuitFiniteOperations

/-! # Lifting linear binary convolution circuits to sign products -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


variable {s t m n C a c : ℕ}

def HoldsBit (x : ℝ) (v : Bit) := (0 < x ∧ v = 0) ∨ (x < 0 ∧ v = 1)

theorem HoldsBit.add {x y : ℝ} {v w : Bit} (h : HoldsBit x v) (k : HoldsBit y w) :
    HoldsBit (x*y) (v+w) := by
  rcases h with ⟨hx,rfl⟩|⟨hx,rfl⟩ <;> rcases k with ⟨hy,rfl⟩|⟨hy,rfl⟩
  · exact Or.inl ⟨mul_pos hx hy,by decide⟩
  · exact Or.inr ⟨mul_neg_of_pos_of_neg hx hy,by decide⟩
  · exact Or.inr ⟨mul_neg_of_neg_of_pos hx hy,by decide⟩
  · exact Or.inl ⟨mul_pos_of_neg_of_neg hx hy,by decide⟩

theorem HoldsBit.read {x y : ℝ} {v w : Bit} (h : HoldsBit x v) (k : HoldsBit y w)
    (he : sign x = sign y) : v = w := by
  rcases h with ⟨hx,rfl⟩|⟨hx,rfl⟩ <;> rcases k with ⟨hy,rfl⟩|⟨hy,rfl⟩
  · rfl
  · simp [sign,hx.not_gt,hx.ne',hy] at he
  · simp [sign,hy.not_gt,hy.ne',hx] at he
  · rfl

/-- A straight-line addition circuit over the two-element field, with free wires. -/
inductive XorCode (f : Bits s → Bits t) : {A : Type} → (Bits s → A → Bit) → ℕ → Prop
  | out {A : Type} {p : Bits s → A → Bit} (w : Fin t → A)
      (correct : ∀ x j, p x (w j) = f x j) : XorCode f p 0
  | add {A : Type} {p : Bits s → A → Bit} {n : ℕ} (i j : A)
      (next : XorCode f (fun x a => Option.elim a (p x i+p x j) (p x)) n) : XorCode f p (1+n)

def FastBinaryConvolution (C : ℕ) :=
  ∀ s t : ℕ, t ≤ s → ∀ h : Bits (s+t), ∃ n ≤ fast C (s+t),
    XorCode (toe h : Bits s → Bits t) (fun x j => Option.elim j 0 x) n

theorem XorCode.lift {f : Bits s → Bits t} {p : Bits s → A → Bit}
    (h : XorCode f p n) : ∀ [Fintype A], ∃ g : Data A → Data (Fin t), DF g n ∧
      ∀ x z, (∀ i, HoldsBit (z i) (p x i)) → ∀ j, HoldsBit (g z j) (f x j) := by
  induction h with
  | out w hw =>
    intro inst
    refine ⟨_,CircuitWork.read true univ w,fun x z hz j => ?_⟩
    rw [← hw]; exact hz _
  | @add A p n i j next ih =>
    intro inst
    obtain ⟨g,hg,he⟩ := ih
    have hu : DF (fun z : Data A => fun a => Option.elim a (z i*z j) z) 1 := by
      have h1 := (df_op .mul (fun _ : Unit => i) (fun _ => j)).keepInputs
      apply (h1.view (fun a : Option A => Option.elim a (.inr ()) Sum.inl)).congr
      intro z a; cases a <;> rfl
    refine ⟨_,hu.thenDo hg,fun x z hz => he x _ ?_⟩
    intro a
    cases a with
    | none => exact (hz i).add (hz j)
    | some l => exact hz l

variable {rat : Bool} {D : Set (Data X)} {F : Data X → Data Y}

theorem read_bits {v : Data X → Bits s} {u : Data X → Data (Fin s)}
    (hu : DF u m) (hv : ∀ x ∈ D, ∀ j, HoldsBit (u x j) (v x j))
    (done : ∀ U ⊆ D, Known U v → Algorithm rat U F a c) :
    Algorithm rat D F (m+a) (c+s) := by
  rw [← Fintype.card_fin s]
  apply Algorithm.bank (df_stage hu)
  intro U hU h
  exact done U hU (fun x hx y hy => funext fun i =>
    (hv x (hU hx) i).read (hv y (hU hy) i) (congrFun (h x hx y hy) i))

theorem compressed (fastMul : FastBinaryConvolution C)
    {v : Data X → Bits s} {u : Data X → Data (Fin s)} (S : Finset (Bits s))
    (hu : DF u m) (hv : ∀ x ∈ D, ∀ j, HoldsBit (u x j) (v x j))
    (hs : ∀ x ∈ D, v x ∈ S) (ht : S.card^2 < 2^t)
    (done : ∀ U ⊆ D, Known U v → Algorithm rat U F a c) :
    Algorithm rat D F (m+fast C (s+s)+a) (c+t) := by
  by_cases h : t ≤ s
  · obtain ⟨w,hw⟩ := good_hash S ht
    obtain ⟨n,hn,code⟩ := fastMul s t h w
    obtain ⟨g,hg,he⟩ := code.lift
    have hc : DF (fun x j => Option.elim j (1:ℝ) (u x)) m := by
      have one : DF (fun _ : Data X => fun _ : Unit => (1:ℝ)) 0 := by
        simpa [ArithmeticFormula.Formula.value,ArithmeticFormula.Formula.operations] using
          df_formula (I := X) (fun _ : Unit => .scalar 1)
      apply ((hu.pair one).view (fun j : Option (Fin s) => Option.elim j (.inr ()) Sum.inl)).congr
      intro x j; cases j <;> rfl
    apply read_bits (v := fun x => toe w (v x))
      (hc.thenDo (hg.mono (hn.trans (fast_le C (by omega)))))
    · intro x hx
      apply he
      intro j
      cases j with
      | none => exact Or.inl ⟨zero_lt_one,rfl⟩
      | some j => exact hv x hx j
    · intro U hU hu'
      exact done U hU (fun x hx y hy => hw (hs x (hU hx)) (hs y (hU hy)) (hu' x hx y hy))
  · exact (read_bits hu hv done).mono (by omega) (by omega)

end MatrixComplexity.BatchedTop1
