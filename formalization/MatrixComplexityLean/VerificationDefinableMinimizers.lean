import MatrixComplexityLean.VerificationDefinableSelection
import MatrixComplexityLean.VerificationLexMin
import MatrixComplexityLean.VerificationDefinableArithmetic

/-!
# Definable selection on a compact fiber

The first-order lexicographic relation is the graph of a function on every
parameter region where the potential is continuous on a compact nonempty
fiber. This is the selection used for the positive-tilt argument.
-/

namespace MatrixComplexity.MatrixProductVerification

open FirstOrder Set

variable {α : Type*} {n : ℕ}

theorem lexMinimizerRelation_elim_iff (K : Set (Fin n → ℝ))
    (potential : ((α ⊕ Fin n) → ℝ) → ℝ) (x : α → ℝ) (z : Fin n → ℝ) :
    Sum.elim x z ∈ lexMinimizerRelation K potential ↔
      z ∈ K ∧ IsMinOn (fun w => potential (Sum.elim x w)) K z ∧
        ∀ y ∈ K, potential (Sum.elim x y) = potential (Sum.elim x z) →
          toLex z ≤ toLex y := by
  have hx : Sum.elim x z ∘ Sum.inl = x := rfl
  have hz : Sum.elim x z ∘ Sum.inr = z := rfl
  simp only [lexMinimizerRelation, mem_ofPred_eq, hx, hz, isMinOn_iff]
  constructor
  · rintro ⟨hzK, hbad⟩
    refine ⟨hzK, fun y hy => le_of_not_gt (fun h => hbad ⟨y, hy, Or.inl h⟩), ?_⟩
    intro y hy heq
    exact le_of_not_gt (fun h => hbad ⟨y, hy, Or.inr ⟨heq, h⟩⟩)
  · rintro ⟨hzK, hmin, hlex⟩
    refine ⟨hzK, ?_⟩
    rintro ⟨y, hy, hsmall | ⟨heq, hlt⟩⟩
    · exact (not_lt_of_ge (hmin y hy)) hsmall
    · exact (not_lt_of_ge (hlex y hy heq)) hlt

/-- A definable continuous minimization problem on a compact nonempty fiber
has a unique lexicographic selection with a definable graph on its domain. -/
theorem exists_definable_lex_minimizer [Finite α] {L : Language} [L.Structure ℝ] {A : Set ℝ}
    (horder : A.Definable₂ L {q : ℝ × ℝ | q.1 < q.2})
    {U : Set (α → ℝ)} (hU : A.Definable L U)
    {K : Set (Fin n → ℝ)} (hKdef : A.Definable L K) (hK : IsCompact K) (hKne : K.Nonempty)
    {potential : ((α ⊕ Fin n) → ℝ) → ℝ} (hpot : A.DefinableFun L potential)
    (hcont : ∀ x ∈ U, ContinuousOn (fun z => potential (Sum.elim x z)) K) :
    ∃ select : (α → ℝ) → Fin n → ℝ,
      (∀ x ∈ U, select x ∈ K ∧ IsMinOn (fun z => potential (Sum.elim x z)) K (select x)) ∧
      A.Definable L {q : (α ⊕ Fin n) → ℝ |
        q ∘ Sum.inl ∈ U ∧ q ∘ Sum.inr = select (q ∘ Sum.inl)} := by
  classical
  let spec (x : α → ℝ) (z : Fin n → ℝ) := Sum.elim x z ∈ lexMinimizerRelation K potential
  have hex (x : α → ℝ) (hx : x ∈ U) : ∃! z, spec x z := by
    simpa only [spec, lexMinimizerRelation_elim_iff] using
      existsUnique_lex_minimizer hK hKne (fun z => potential (Sum.elim x z)) (hcont x hx)
  let select (x : α → ℝ) := if hx : x ∈ U then (hex x hx).exists.choose else 0
  have hsel (x : α → ℝ) (hx : x ∈ U) : spec x (select x) := by
    simpa only [select, dite_eq_left hx] using (hex x hx).exists.choose_spec
  refine ⟨select, ?_, ?_⟩
  · intro x hx
    obtain ⟨hmem, hmin, _⟩ := (lexMinimizerRelation_elim_iff K potential x (select x)).mp
      (hsel x hx)
    exact ⟨hmem, hmin⟩
  · have heq : {q : (α ⊕ Fin n) → ℝ | q ∘ Sum.inl ∈ U ∧ q ∘ Sum.inr = select (q ∘ Sum.inl)} =
        {q | q ∘ Sum.inl ∈ U} ∩ lexMinimizerRelation K potential := by
      ext q
      have hsplit : Sum.elim (q ∘ Sum.inl) (q ∘ Sum.inr) = q := by
        funext i
        cases i <;> rfl
      constructor
      · rintro ⟨hx, hz⟩
        refine ⟨hx, ?_⟩
        have h := hsel (q ∘ Sum.inl) hx
        change Sum.elim (q ∘ Sum.inl) (select (q ∘ Sum.inl)) ∈ lexMinimizerRelation K potential at h
        rwa [← hz, hsplit] at h
      · intro hq
        refine ⟨hq.1, (hex (q ∘ Sum.inl) hq.1).unique ?_ (hsel _ hq.1)⟩
        change Sum.elim (q ∘ Sum.inl) (q ∘ Sum.inr) ∈ lexMinimizerRelation K potential
        simpa only [hsplit] using hq.2
    rw [heq]
    exact (hU.preimage_comp Sum.inl).inter (definable_lexMinimizerRelation horder hKdef hpot)

open AnalyticRank in
/-- Linear tilting preserves definability when the scale, tilt vector, and
claimed output coordinates are among the variables or definable functions. -/
theorem definable_tiltedPotential {Γ X Z : Type*} [Fintype Z]
    {n : ℕ} {L : Language} [L.Structure ℝ] {A : Set ℝ}
    (F : DefinableFieldOperations L A) (htwo : 2 ∈ A)
    (program : Program X n) (tests : List (Fin n × Fin n))
    (input : (Γ → ℝ) → X → ℝ) (hvalue : ∀ i, A.DefinableFun L (fun x => program.eval (input x) i))
    (scale : (Γ → ℝ) → ℝ) (hscale : A.DefinableFun L scale)
    (tilt claim : (Γ → ℝ) → Z → ℝ)
    (htilt : ∀ i, A.DefinableFun L (fun x => tilt x i))
    (hclaim : ∀ i, A.DefinableFun L (fun x => claim x i)) :
    A.DefinableFun L (fun x => program.equalityPotential tests (input x) -
      scale x * ∑ i, tilt x i * claim x i) := by
  classical
  have hsum (s : Finset Z) : A.DefinableFun L (fun x => ∑ i ∈ s, tilt x i * claim x i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using L.definableFun_const Γ F.zero_mem
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact definable_binary_comp F.add (definable_binary_comp F.mul (htilt i) (hclaim i)) ih
  exact definable_binary_comp (f := (· - ·)) F.sub
    (program.definable_equalityPotential F htwo tests input hvalue)
    (definable_binary_comp F.mul hscale (hsum Finset.univ))

end MatrixComplexity.MatrixProductVerification
