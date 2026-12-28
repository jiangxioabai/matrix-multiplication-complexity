import MatrixComplexityLean.SeedPaddingCost

/-! # Achievable exponents, pointwise risk and a simultaneous perfect-completeness witness -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Rates
open Deck Construction Real DeltaRule.RectangularRankPowerProgram

/-- The seed count and the error probabilities are specified at each
size. The external size parameter can be different from every dimension. -/
structure Setup where
  p : ℕ
  d : ℕ
  q : ℕ
  s : ℕ
  c : ℝ
  ε : ℝ
  hp : 0 < p
  hd : 0 < d
  hq : 0 < q
  hs : 0 < s
  he : 0 ≤ ε
  hc : ε < c
  one : c ≤ 1

instance (e : Setup) : NeZero e.s := ⟨e.hs.ne'⟩

def Setup.need (e : Setup) := threshold e.s e.ε
theorem Setup.hk (e : Setup) : 0 < e.need := threshold_pos _ _
abbrev Trials (e : Setup) (F : Type) := Deck (Fin e.s) F e.p e.d e.q

structure Shape (e : ℕ → Setup) (P D Q K : ℝ) : Prop where
  p : Grows (fun n => (e n).p) P
  d : Grows (fun n => (e n).d) D
  q : Grows (fun n => (e n).q) Q
  k : Grows (fun n => (e n).need) K
  poly : ∃ B, NatUpper (fun n => (e n).s) B
  gap : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ (e n).c-(e n).ε

inductive Use | gates | work
inductive Risk | worst | mean

def Use.read (u : Use) (b : Bill) : ℝ :=
  match u with
  | .gates => b.gates
  | .work => b.work

def Bounded (e : Setup) (F : Type) (A : Trials e F) (u : Use) (b : Risk) (t : ℝ) :=
  ∀ x, match b with
  | .worst => ∀ i, u.read (A i x) ≤ t
  | .mean => (uniform (Fin e.s)).expected (fun i => u.read (A i x)) ≤ t

def Attains [RCLike F] (R : Rules F) (e : Setup) (u : Use) (b : Risk) (t : ℝ) :=
  ∃ A : Trials e F, Valid R A (uniform _) e.c e.ε ∧ Bounded e F A u b t

def Achievable [RCLike F] (R : Rules F) (e : ℕ → Setup) (u : Use) (b : Risk) (X : ℝ) :=
  ∃ f, Admissible f X ∧ ∀ᶠ n in atTop, Attains R (e n) u b (f n)

def Perfect [RCLike F] (R : Rules F) (e : Setup) (m t : ℕ) :=
  ∃ A : Trials e F, Valid R A (uniform _) 1 e.ε ∧
    Budget A m ∧ ∀ i x, (A i x).work ≤ t

def Joint [RCLike F] (R : Rules F) (e : ℕ → Setup) (G T : ℝ) :=
  ∃ g t, NatUpper g G ∧ NatUpper t T ∧ ∀ᶠ n in atTop, Perfect R (e n) (g n) (t n)

def Sharp [RCLike F] (R : Rules F) (e : ℕ → Setup) (u : Use) (X : ℝ) :=
  ∀ b Z, Achievable R e u b Z ↔ X ≤ Z

structure Exact [RCLike F] (R : Rules F) (e : ℕ → Setup) (G T : ℝ) : Prop where
  joint : Joint R e G T
  nonlinear : Sharp R e .gates G
  total : Sharp R e .work T

variable {F : Type} [RCLike F] {R : Rules F} {e : ℕ → Setup}
    {P D Q H X Y Z K G B : ℝ}
    {u : Use} {b : Risk}

theorem Bounded.mean {z : Setup} {A : Trials z F} {t : ℝ}
    (h : Bounded z F A u b t) : Bounded z F A u .mean t := by
  cases b with
  | mean => exact h
  | worst => exact fun x => Law.upper _ (h x)

theorem Bounded.worst {z : Setup} {A : Trials z F} {t : ℝ}
    (h : Bounded z F A u .worst t) (b : Risk) : Bounded z F A u b t := by
  cases b with
  | mean => exact h.mean
  | worst => exact h

theorem Achievable.weaken (h : Achievable R e u b X) (hx : X ≤ Y) : Achievable R e u b Y := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨_,hf.weaken hx,he⟩

theorem Joint.achieves (h : Joint R e G B) (b : Risk) :
    Achievable R e .gates b G ∧ Achievable R e .work b B := by
  obtain ⟨g,t,hg,ht,hp⟩ := h
  have he : ∀ᶠ n in atTop, Attains R (e n) .gates b (g n) ∧ Attains R (e n) .work b (t n) := by
    filter_upwards [hp] with n hn
    obtain ⟨A,hA,ha,hb⟩ := hn
    have hV : Valid R A (uniform _) (e n).c (e n).ε :=
      ⟨hA.computes,fun x hx => (e n).one.trans (hA.complete _ hx),hA.sound⟩
    exact ⟨⟨A,hV,Bounded.worst (u:=.gates) (fun x i => Nat.cast_le.mpr (ha i x)) b⟩,
      ⟨A,hV,Bounded.worst (u:=.work) (fun x i => Nat.cast_le.mpr (hb i x)) b⟩⟩
  exact ⟨⟨_,hg,he.mono fun _ h => h.1⟩,⟨_,ht,he.mono fun _ h => h.2⟩⟩

end Rates

end Machines

end MatrixComplexity.LimitedRandomness
