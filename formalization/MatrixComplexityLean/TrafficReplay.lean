import MatrixComplexityLean.TrafficLoad
import MatrixComplexityLean.TrafficPhase

/-! # Extracting a bounded-register replay of each traffic phase -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {q : Task X O} {S R W : State X O}

variable {A B C D E : Set (Scalar X)} {f g u : Scalar X}

inductive Replay (U : Set (Data X)) (A : Set (Scalar X)) (M : ℕ) :
    Set (Scalar X) → Prop
  | base (h : Small A M) : Replay U A M A
  | thin {B C : Set (Scalar X)} (h : Replay U A M B) (he : C ⊆ B) : Replay U A M C
  | step {B C : Set (Scalar X)} {f : Scalar X} (h : Replay U A M B) (g : GateOp U B f)
      (he : C ⊆ insert f B) (hc : Small C M) : Replay U A M C

variable {U : Set (Data X)}

theorem Replay.size (h : Replay U A M B) : Small B M := by
  induction h with
  | base h => exact h
  | thin _ he ih => exact ih.mono he le_rfl
  | step _ _ _ hc => exact hc

theorem GateOp.weaken (g : GateOp U B f) (he : B ⊆ C) : GateOp U C f := by
  cases g with
  | copy a => exact .copy (available_mono a he)
  | add a b => exact .add (available_mono a he) (available_mono b he)
  | sub a b => exact .sub (available_mono a he) (available_mono b he)
  | mul a b => exact .mul (available_mono a he) (available_mono b he)
  | div a b e => exact .div (available_mono a he) (available_mono b he) e
  | exp a => exact .exp (available_mono a he)
  | log a e => exact .log (available_mono a he) e

theorem Replay.space (h : Replay U A M B) (he : M ≤ n) : Replay U A n B := by
  induction h with
  | base h => exact .base (h.mono Subset.rfl he)
  | thin _ e ih => exact ih.thin e
  | step _ g e hc ih => exact ih.step g e (hc.mono Subset.rfl he)

theorem Replay.extra (h : Replay U A M B) (f : Scalar X) :
    Replay U (insert f A) (M+1) (insert f B) := by
  induction h with
  | base h => exact .base (h.insert _)
  | thin _ he ih => exact ih.thin (insert_subset_insert he)
  | step _ g e hc ih => exact ih.step (g.weaken (subset_insert _ _)) (by grind) (hc.insert _)

def live (S : State X O) := S.fast ∪ S.slow

theorem Run.replica (h : Run q S R t) (hs : Sound q S) :
    ∃ A B, A ⊆ live S ∧ Small A (q.mem+t) ∧ Small B t ∧ R.slow ⊆ S.slow ∪ B ∧
      Replay q.domain A (q.mem+t) (R.fast ∪ B) := by
  induction h with
  | nil =>
    refine ⟨S.fast,∅,subset_union_left,hs.fast,Small.empty _,subset_union_left,?_⟩
    rw [union_empty]
    exact .base hs.fast
  | @snoc P R s t h g ih =>
    obtain ⟨A,B,ha,ha',hb,hb',hh⟩ := ih
    have hs' := g.sound (h.sound hs)
    cases g with
    | drop he =>
      exact ⟨_,_,ha,ha',hb,hb',hh.thin (union_subset_union he Subset.rfl)⟩
    | @store f W hf _ _ =>
      refine ⟨_,insert f B,ha,ha'.mono Subset.rfl (by omega),hb.insert _,?_,
        (hh.space (by omega)).thin ?_⟩
      · change insert f P.slow ⊆ _;grind
      · change P.fast ∪ insert f B ⊆ _;grind
    | @gate f C hf he hc =>
      refine ⟨_,B,ha,ha',hb,hb',hh.step (hf.weaken subset_union_left) ?_ (hc.union hb)⟩
      change C ∪ B ⊆ _
      grind
    | @read f C hf he hc =>
      rcases hb' hf with hv|hv
      · refine ⟨insert f A,B,insert_subset (Or.inr hv) ha,by
          rw [← add_assoc]; exact ha'.insert _,hb.mono Subset.rfl (by omega),hb',?_⟩
        rw [← add_assoc]
        exact (hh.extra _).thin (by change C ∪ B ⊆ _;grind)
      · exact ⟨_,_,ha,ha'.mono Subset.rfl (by omega),hb.mono Subset.rfl (by omega),hb',
          (hh.space (by omega)).thin (by change C ∪ B ⊆ _;grind)⟩

structure Piece (q : Task X O) (S R : State X O) (A B : Set (Scalar X)) : Prop where
  start : A ⊆ live S
  count : Small A (2*q.mem)
  replay : Replay q.domain A (2*q.mem) B
  final : live R ⊆ live S ∪ B

theorem Run.piece (h : Run q S R t) (hs : Sound q S) (ht : t ≤ q.mem) :
    ∃ A B, Piece q S R A B := by
  obtain ⟨A,B,ha,ha',hb,hb',hh⟩ := h.replica hs
  exact ⟨_,_,ha,ha'.mono Subset.rfl (by omega),hh.space (by omega),by unfold live;grind⟩

theorem Run.parts (h : Run q S R t) (hm : 0 < q.mem) (hs : Sound q S)
    (P : State X O → ℕ → Prop) (k : ℕ) (hk : P S k)
    (step : ∀ {Y Z n A B}, Piece q Y Z A B → P Y n → P Z (n+1)) :
    ∃ p, Count q.mem t p ∧ P R (k+p) := by
  induction t using Nat.strong_induction_on generalizing S k with
  | h t ih =>
    by_cases ht : t ≤ q.mem
    · obtain ⟨_,_,hp⟩ := h.piece hs ht
      exact ⟨1,⟨one_pos,Or.inl rfl,by simpa⟩,step hp hk⟩
    obtain ⟨Y,hY,hR⟩ := h.split (le_of_not_ge ht)
    obtain ⟨_,_,hp⟩ := hY.piece hs le_rfl
    obtain ⟨p,⟨hp₀,hp₁,hp₂⟩,hZ⟩ := ih _ (by omega) hR (hY.sound hs) (k+1) (step hp hk)
    refine ⟨p+1,⟨by omega,Or.inr ?_,?_⟩,by rwa [show k+(p+1)=k+1+p by omega]⟩
    · rw [Nat.add_sub_cancel]
      rcases hp₁ with rfl|hh
      · simpa using lt_of_not_ge ht
      · rw [Nat.sub_mul,one_mul] at hh; omega
    · rw [Nat.succ_mul]; omega

end MatrixComplexity.Communication
