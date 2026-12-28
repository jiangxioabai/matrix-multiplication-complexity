import MatrixComplexityLean.VerificationDefinableMinimizers
import MatrixComplexityLean.VerificationDefinableDerivative
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# A total first-order extension of the selected coordinates

Outside the region where a minimizer exists, the selector may be set
to zero. The formula quantifies only over finitely many real variables.
The proof does not require the frozen path region to be definable.
-/

noncomputable section
namespace MatrixComplexity.MatrixProductVerification

open FirstOrder Set AnalyticRank

variable {L : Language} [L.Structure ℝ]

structure ExpField (L : Language) [L.Structure ℝ] : Prop where
  ops : DefinableFieldOperations L univ
  exp : DefinableFun L univ (fun x : Fin 1 → ℝ => Real.exp (x 0))
  lt : Definable₂ univ L {q : ℝ × ℝ | q.1 < q.2}

theorem ExpField.compare {ι : Type*} (F : ExpField L) {f g : (ι → ℝ) → ℝ}
    (a : DefinableFun L univ f) (b : DefinableFun L univ g) :
    Definable univ L {x | f x < g x} := by
  have h : DefinableMap L univ (fun x => ![f x, g x]) := by
    simp [DefinableMap,a,b]
  exact F.lt.preimage_map h

theorem ExpField.closedBox {ι : Type*} [Fintype ι] (F : ExpField L)
    (x : ι → ℝ) (r : ℝ) (hr : 0 ≤ r) : Definable univ L (Metric.closedBall x r) := by
  let left (i : ι) := {y : ι → ℝ | y i < x i - r}
  let right (i : ι) := {y : ι → ℝ | x i + r < y i}
  have hl (i : ι) : Definable univ L (left i) :=
    F.compare (DefinableFun.proj L) (L.definableFun_const _ (mem_univ _))
  have hu (i : ι) : Definable univ L (right i) :=
    F.compare (L.definableFun_const _ (mem_univ _)) (DefinableFun.proj L)
  convert definable_iInter_of_finite (fun i => ((hl i).union (hu i)).compl) using 1
  ext y
  simp only [closedBall_pi x hr, Set.mem_pi, mem_univ, forall_true_left, Metric.mem_closedBall,
    Real.dist_eq, abs_le, mem_iInter, mem_compl_iff, mem_union, left, right, mem_setOf_eq]
  apply forall_congr'
  intro i
  push Not
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

variable {α β : Type*} [Finite α] [Finite β]

/-- If the graph of a partial function is definable then so is the
extension by zero, coordinate by coordinate. -/
theorem definable_partial_extension {R : Set ((α ⊕ β) → ℝ)} (hR : Definable univ L R)
    (hu : ∀ x y z, Sum.elim x y ∈ R → Sum.elim x z ∈ R → y = z) :
    ∃ g : (α → ℝ) → β → ℝ, DefinableMap L univ g ∧
      ∀ x y, Sum.elim x y ∈ R → g x = y := by
  classical
  let S (x : α → ℝ) (y : β → ℝ) := Sum.elim x y ∈ R
  let g (x : α → ℝ) : β → ℝ := if h : ∃ y, S x y then h.choose else 0
  have he (x y) (hy : Sum.elim x y ∈ R) : g x = y := by
    have h : ∃ y, S x y := ⟨y,hy⟩
    rw [show g x = h.choose from dif_pos h]
    exact hu x _ y h.choose_spec hy
  refine ⟨g, ?_, he⟩
  intro i
  let pick : α ⊕ β → Option α ⊕ β := Sum.elim (Sum.inl ∘ some) Sum.inr
  have hgraph := hR.preimage_comp pick
  have hat : Definable univ L {q : Option α ⊕ β → ℝ | q (.inr i) = q (.inl none)} :=
    (DefinableFun.proj L).ofPred_eq (DefinableFun.proj L)
  have hzero : Definable univ L {q : Option α → ℝ | q none = 0} :=
    (DefinableFun.proj L).ofPred_eq_const (mem_univ _)
  have hd := (hgraph.inter hat).exists_of_finite.union
    ((hR.exists_of_finite.preimage_comp some).compl.inter hzero)
  change Definable univ L {q : Option α → ℝ | g (q ∘ some) i = q none}
  convert hd using 1
  ext q
  have hre (y : β → ℝ) : Sum.elim q y ∘ pick = Sum.elim (q ∘ some) y := by
    funext a
    cases a <;> rfl
  simp only [mem_union, mem_inter_iff, mem_preimage, mem_setOf_eq, mem_compl_iff, hre,
    Sum.elim_inl, Sum.elim_inr]
  by_cases h : ∃ y, S (q ∘ some) y
  · obtain ⟨y,hy⟩ := h
    constructor
    · intro hq
      exact Or.inl ⟨y,hy,(congrFun (he _ _ hy).symm i).trans hq⟩
    · rintro (⟨z,hz,hq⟩ | ⟨h',_⟩)
      · exact (congrFun (he _ _ hz) i).trans hq
      · exact (h' ⟨y,hy⟩).elim
  · rw [show g (q ∘ some) = 0 from dif_neg h]
    constructor
    · intro hq
      exact Or.inr ⟨h,hq.symm⟩
    · rintro (⟨y,hy,_⟩ | ⟨_,hq⟩)
      · exact (h ⟨y,hy⟩).elim
      · exact hq.symm

theorem ExpField.lex_select {n : ℕ} (F : ExpField L)
    {K : Set (Fin n → ℝ)} (hk : Definable univ L K)
    {f : ((α ⊕ Fin n) → ℝ) → ℝ} (hf : DefinableFun L univ f) :
    ∃ g : (α → ℝ) → Fin n → ℝ, DefinableMap L univ g ∧
    ∀ x y, y ∈ K → IsMinOn (fun z => f (Sum.elim x z)) K y →
      (∀ z ∈ K, f (Sum.elim x z) = f (Sum.elim x y) → toLex y ≤ toLex z) → g x = y := by
  have hR := definable_lexMinimizerRelation F.lt hk hf
  have hu (x y z) (hy : Sum.elim x y ∈ lexMinimizerRelation K f)
      (hz : Sum.elim x z ∈ lexMinimizerRelation K f) : y = z := by
    obtain ⟨hy,hym,hy₁⟩ := (lexMinimizerRelation_elim_iff K f x y).mp hy
    obtain ⟨hz,hzm,hz₁⟩ := (lexMinimizerRelation_elim_iff K f x z).mp hz
    have he : f (Sum.elim x y) = f (Sum.elim x z) :=
      le_antisymm (isMinOn_iff.mp hym _ hz) (isMinOn_iff.mp hzm _ hy)
    exact congrArg ofLex (le_antisymm (hy₁ z hz he.symm) (hz₁ y hy he))
  obtain ⟨g,hg,h⟩ := definable_partial_extension hR hu
  exact ⟨g,hg,fun x y hy hm hl => h x y ((lexMinimizerRelation_elim_iff K f x y).mpr ⟨hy,hm,hl⟩)⟩

end MatrixComplexity.MatrixProductVerification
