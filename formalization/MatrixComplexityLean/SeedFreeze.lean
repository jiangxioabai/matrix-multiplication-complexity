import MatrixComplexityLean.SeedFrame

/-! # Compiling each realized history with the original nonlinear count -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

variable [RCLike F] {R : Rules F} {U V : Set (I → F)} {P Q : Bank F I}
  {f g : Signal F I} {out : (I → F) → Bill}
variable [Fintype I]
open Straight
local notation "ι" => RingHom.id F
variable {T : Type} [Fintype T] (S : Straight F I T m)

variable {Z : Straight F I (Fin k) m}

theorem Frame.eq_test (h : Frame R.ops Z U P) (hf : f ∈ P) (hg : g ∈ P) :
    ∃ S : Straight F I (Fin (k+1)) m, Frame R.ops S (branch U f g {0}) P := by
  obtain ⟨r,hr⟩ := (h.regs f hf).sub (h.regs g hg)
  refine ⟨guard Z r,⟨?_,?_,?_⟩,?_⟩
  · exact fun x hx => (guard_valid _ _ _ _).mpr (h.valid x hx.1)
  · intro x hx
    rw [guard_res,hr]
    exact ⟨h.holds x hx.1,hx.2⟩
  · intro x hx
    filter_upwards [h.localize x hx.1] with y hy he
    rw [guard_res,hr] at he
    exact ⟨hy he.1,he.2⟩
  intro f hf
  obtain ⟨s,hs⟩ := h.regs _ hf
  exact ⟨s,fun x => by rw [guard_run,hs]⟩


theorem Frame.gate (h : Frame R.ops Z U P) (hf : f ∈ P) (hg : g ∈ P) (op : Op)
    (hv : ∀ x ∈ U, op.valid R.ops (f x) (g x)) :
    ∃ S : Straight F I (Fin k) (m+1), Frame R.ops S U
      (insert (fun x => op.act R.ops (f x) (g x)) P) := by
  obtain ⟨r,hr⟩ := h.regs f hf
  obtain ⟨s,hs⟩ := h.regs g hg
  let G := (⟨op,r,s⟩ : Gate F (Reg I m))
  refine ⟨more Z G,⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    exact more_valid Z G _ _ (h.valid x hx) (by simpa [G,hr,hs] using hv x hx)
  · intro x hx
    rw [more_res,h.holds x hx]
  · intro x hx
    simpa only [more_res] using h.localize x hx
  rintro u (rfl|hu)
  · exact ⟨signalRow (.inr (Fin.last m)),fun x => by
      rw [more_run,signalRow_app,snoc_new]; simp only [G,applyGate,hr,hs]⟩
  obtain ⟨a,ha⟩ := h.regs u hu
  exact ⟨nextRow a,fun x => by rw [more_run,next_app,ha]⟩

theorem Frame.step (h : Frame R.ops Z U P) (step : Step R U P Q a b) :
    ∃ S : Straight F I (Fin k) (m+a), Frame R.ops S U Q := by
  cases step with
  | add hf hg | plus _ hf hg => exact ⟨Z,h.append ((h.regs _ hf).add (h.regs _ hg))⟩
  | sub hf hg => exact ⟨Z,h.append ((h.regs _ hf).sub (h.regs _ hg))⟩
  | scale c _ hf => exact ⟨Z,h.append ((h.regs _ hf).scale c)⟩
  | gate op hf hg hv => exact h.gate hf hg op hv

theorem History.frame (h : History R U P m n) (hs : Smooth R.ops) :
    ∃ k, ∃ S : Straight F I (Fin k) m, Frame R.ops S U P := by
  induction h with
  | empty => exact ⟨_,_,begin_frame _⟩
  | step h st ih =>
    obtain ⟨k,S,hS⟩ := ih
    exact ⟨k,hS.step st⟩
  | test h hf hg he ih =>
    obtain ⟨k,S,hS⟩ := ih
    rcases he with rfl|rfl|rfl
    · exact ⟨k+1,hS.eq_test hf hg⟩
    · exact ⟨k,S,hS.open_test hs hf hg R.lo⟩
    exact ⟨k,S,hS.open_test hs hf hg R.ro⟩

end Machines

end MatrixComplexity.LimitedRandomness
