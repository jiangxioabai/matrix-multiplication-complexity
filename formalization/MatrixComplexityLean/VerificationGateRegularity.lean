import MatrixComplexityLean.VerificationAnalyticRank
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Regular domains of real arithmetic programs

Finite programs using the standard gates are smooth on the open domain
where division denominators are nonzero and logarithm arguments are positive.
-/

namespace MatrixComplexity.MatrixProductVerification.AnalyticRank

open Filter Set
open scoped ContDiff Topology

variable {X : Type*}

/-- The half-squared equality residuals of a fixed accepting path. -/
noncomputable def Program.equalityPotential {n : ℕ} (P : Program X n)
    (tests : List (Fin n × Fin n)) (input : X → ℝ) : ℝ :=
  (tests.map fun e => (P.eval input e.1 - P.eval input e.2) ^ 2).sum / 2

/-- Each register has derivatives of every order at a regular point of a
standard program. The gate domain hypotheses are used at divisions and logs. -/
theorem Program.contDiffAt_eval [Fintype X] {n : ℕ} {order : ℕ∞ω}
    (P : Program X n) (base : X → ℝ) (h : P.StandardRegularAt base) (g : Fin n) :
    ContDiffAt ℝ order (fun value => P.eval value g) base := by
  induction P with
  | empty => exact Fin.elim0 g
  | push prev gate ih =>
    have hprev := ih h.1
    refine Fin.cases ?_ hprev g
    cases gate with
    | constant a => exact contDiffAt_const
    | input x => exact contDiffAt_apply ℝ ℝ x base
    | add a b => exact (hprev a).add (hprev b)
    | sub a b => exact (hprev a).sub (hprev b)
    | unary op a =>
      have hkind : op = Unary.exp ∨ (op = Unary.log ∧ 0 < prev.eval base a) := h.2
      rcases hkind with rfl | ⟨rfl, ha⟩
      · exact (hprev a).exp
      · exact (hprev a).log ha.ne'
    | binary op a b =>
      have hkind : op = Binary.mul ∨ (op = Binary.div ∧ prev.eval base b ≠ 0) := h.2
      rcases hkind with rfl | ⟨rfl, hb⟩
      · exact (hprev a).mul (hprev b)
      · exact (hprev a).div (hprev b) hb

/-- Definedness in the strict domain of a standard straight-line program
persists in a neighborhood. This applies to the forward and reverse passes. -/
theorem Program.isOpen_standardRegularAt [Fintype X] {n : ℕ} (P : Program X n) :
    IsOpen {base : X → ℝ | P.StandardRegularAt base} := by
  induction P with
  | empty =>
    simp [Program.StandardRegularAt]
  | push prev gate ih =>
    apply isOpen_iff_mem_nhds.mpr
    intro base hbase
    have hbase' : (prev.push gate).StandardRegularAt base := hbase
    have hprev : prev.StandardRegularAt base := hbase'.1
    have hnear : ∀ᶠ x in 𝓝 base, prev.StandardRegularAt x := ih.mem_nhds hprev
    cases gate with
    | constant _ => exact hnear.mono (fun _ hx => ⟨hx, trivial⟩)
    | input _ => exact hnear.mono (fun _ hx => ⟨hx, trivial⟩)
    | add _ _ => exact hnear.mono (fun _ hx => ⟨hx, trivial⟩)
    | sub _ _ => exact hnear.mono (fun _ hx => ⟨hx, trivial⟩)
    | unary op a =>
      have hkind : op = Unary.exp ∨ (op = Unary.log ∧ 0 < prev.eval base a) := hbase'.2
      rcases hkind with rfl | ⟨rfl, ha⟩
      · exact hnear.mono (fun _ hx => ⟨hx, Or.inl rfl⟩)
      · have hcont := (prev.contDiffAt_eval (order := 1) base hprev a).continuousAt
        have hpos : ∀ᶠ x in 𝓝 base, 0 < prev.eval x a := hcont.eventually (Ioi_mem_nhds ha)
        exact (hnear.and hpos).mono (fun _ hx => ⟨hx.1, Or.inr ⟨rfl, hx.2⟩⟩)
    | binary op a b =>
      have hkind : op = Binary.mul ∨ (op = Binary.div ∧ prev.eval base b ≠ 0) := hbase'.2
      rcases hkind with rfl | ⟨rfl, hb⟩
      · exact hnear.mono (fun _ hx => ⟨hx, Or.inl rfl⟩)
      · have hcont := (prev.contDiffAt_eval (order := 1) base hprev b).continuousAt
        have hopen : IsOpen (({(0 : ℝ)} : Set ℝ)ᶜ) := isClosed_singleton.isOpen_compl
        have hnonzero : ∀ᶠ x in 𝓝 base, prev.eval x b ≠ 0 := hcont.eventually (hopen.mem_nhds hb)
        exact (hnear.and hnonzero).mono (fun _ hx => ⟨hx.1, Or.inr ⟨rfl, hx.2⟩⟩)

end MatrixComplexity.MatrixProductVerification.AnalyticRank
