import Mathlib.ModelTheory.Definability
import Mathlib.Order.PiLex
import Mathlib.Data.Finite.Sum

/-!
# Definability of a lexicographic minimum

The selected point is feasible and has no witness of a strictly lower
potential or an equal potential with smaller lexicographic coordinates.
Finite quantification in the ground structure yields its defining formula.
-/

namespace MatrixComplexity.MatrixProductVerification

open Set FirstOrder

variable {L : Language} {M : Type*} [L.Structure M] [LinearOrder M]
variable {A : Set M}

private theorem definable_lt {γ : Type*} {f g : (γ → M) → M}
    (hOrder : A.Definable₂ L {q : M × M | q.1 < q.2})
    (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.Definable L {v : γ → M | f v < g v} := by
  have hF : A.DefinableMap L (fun v => ![f v, g v]) := by
    simp [DefinableMap, hf, hg]
  exact hOrder.preimage_map hF

/-- Definability of lexicographic strict comparison after two maps from the
ambient variables to the coordinate positions. Only finitely many positions
are compared. -/
private theorem definable_lex {β γ : Type*} [Finite β] [LinearOrder β]
    (hOrder : A.Definable₂ L {q : M × M | q.1 < q.2}) (x y : β → γ) :
    A.Definable L {q : γ → M | Pi.Lex (· < ·) (· < ·) (q ∘ x) (q ∘ y)} := by
  let earlierMatches (i : β) : Set (γ → M) := ⋂ j : {j : β // j < i}, {q | q (x j) = q (y j)}
  have hearlier (i : β) : A.Definable L (earlierMatches i) := by
    apply definable_iInter_of_finite
    intro j
    exact (DefinableFun.proj L (i := x j)).ofPred_eq (DefinableFun.proj L (i := y j))
  have hcase (i : β) : A.Definable L (earlierMatches i ∩ {q | q (x i) < q (y i)}) :=
    (hearlier i).inter (definable_lt hOrder (DefinableFun.proj L (i := x i))
      (DefinableFun.proj L (i := y i)))
  have h := definable_iUnion_of_finite hcase
  convert h using 1
  ext q
  simp [Pi.Lex, earlierMatches]

/-- The variables consist of the parameters, followed by all coordinates of
the selected point. A competitor with equal potential is tested by strict
lexicographic order. -/
def lexMinimizerRelation {α β : Type*} [LinearOrder β]
    (K : Set (β → M)) (potential : ((α ⊕ β) → M) → M) : Set ((α ⊕ β) → M) :=
  {q | q ∘ Sum.inr ∈ K ∧ ¬ ∃ y ∈ K,
    potential (Sum.elim (q ∘ Sum.inl) y) < potential q ∨
      (potential (Sum.elim (q ∘ Sum.inl) y) = potential q ∧
        Pi.Lex (· < ·) (· < ·) y (q ∘ Sum.inr))}

/-- In any ordered structure with definable strict order, the lexicographic
minimizer relation of a definable potential on a definable fiber is definable.
The existence and smoothness of selected minimizers are analytic properties. -/
theorem definable_lexMinimizerRelation {α β : Type*} [Finite α] [Finite β] [LinearOrder β]
    (hOrder : A.Definable₂ L {q : M × M | q.1 < q.2})
    {K : Set (β → M)} (hK : A.Definable L K)
    {potential : ((α ⊕ β) → M) → M} (hPotential : A.DefinableFun L potential) :
    A.Definable L (lexMinimizerRelation K potential) := by
  let candidate : α ⊕ β → (α ⊕ β) ⊕ β := Sum.inl
  let replaceChoice : α ⊕ β → (α ⊕ β) ⊕ β :=
    Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  let oldValue (q : ((α ⊕ β) ⊕ β) → M) := potential (q ∘ candidate)
  let newValue (q : ((α ⊕ β) ⊕ β) → M) := potential (q ∘ replaceChoice)
  have hold : A.DefinableFun L oldValue :=
    hPotential.comp (fun i => DefinableFun.proj L (i := candidate i))
  have hnew : A.DefinableFun L newValue :=
    hPotential.comp (fun i => DefinableFun.proj L (i := replaceChoice i))
  let beats : Set (((α ⊕ β) ⊕ β) → M) :=
    {q | q ∘ Sum.inr ∈ K} ∩
      ({q | newValue q < oldValue q} ∪ ({q | newValue q = oldValue q} ∩
        {q | Pi.Lex (· < ·) (· < ·) (q ∘ Sum.inr) (q ∘ (Sum.inl ∘ Sum.inr))}))
  have hbeats : A.Definable L beats :=
    (hK.preimage_comp Sum.inr).inter
      ((definable_lt hOrder hnew hold).union
        ((hnew.ofPred_eq hold).inter (definable_lex hOrder Sum.inr (Sum.inl ∘ Sum.inr))))
  have hbad := hbeats.exists_of_finite
  have hdef := (hK.preimage_comp (Sum.inr : β → α ⊕ β)).inter hbad.compl
  convert hdef using 1
  ext q
  have hreplace (y : β → M) : (Sum.elim q y) ∘ replaceChoice = Sum.elim (q ∘ Sum.inl) y := by
    funext i
    cases i <;> rfl
  have hchosen (y : β → M) : (Sum.elim q y) ∘ (Sum.inl ∘ Sum.inr) = q ∘ Sum.inr := by
    funext i
    rfl
  simp [lexMinimizerRelation, beats, oldValue, newValue, candidate, hreplace, hchosen]

end MatrixComplexity.MatrixProductVerification
