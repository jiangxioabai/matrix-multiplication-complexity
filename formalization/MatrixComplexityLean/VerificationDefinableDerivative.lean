import MatrixComplexityLean.VerificationDefinableArithmetic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Tauto

/-!
# First-order definability of coordinate derivatives

The ordinary derivative graph is given by the real epsilon–delta condition for the slope.
The condition quantifies over a tolerance, a radius, and a comparison input. All other
coordinates are held fixed.
-/

namespace MatrixComplexity.MatrixProductVerification

open FirstOrder Set AnalyticRank

variable {L : Language} [L.Structure ℝ] {A : Set ℝ}

private theorem definable_strict_comparison {γ : Type*} {f g : (γ → ℝ) → ℝ}
    (order : A.Definable₂ L {p : ℝ × ℝ | p.1 < p.2})
    (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.Definable L {p : γ → ℝ | f p < g p} := by
  have hpair : A.DefinableMap L (fun p => ![f p, g p]) := by
    simp [DefinableMap, hf, hg]
  exact order.preimage_map hpair

private theorem definable_abs_comparison {γ : Type*} {f g : (γ → ℝ) → ℝ}
    (F : DefinableFieldOperations L A) (order : A.Definable₂ L {p : ℝ × ℝ | p.1 < p.2})
    (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.Definable L {p : γ → ℝ | |f p| < g p} := by
  have hneg := definable_binary_comp F.sub (L.definableFun_const γ F.zero_mem) hg
  convert (definable_strict_comparison order hneg hf).inter
    (definable_strict_comparison order hf hg) using 1
  ext p
  simp [abs_lt]

private theorem definable_positive_last {γ : Type*}
    (F : DefinableFieldOperations L A) (order : A.Definable₂ L {p : ℝ × ℝ | p.1 < p.2}) :
    A.Definable L {p : (γ ⊕ Unit) → ℝ | 0 < p (Sum.inr ())} :=
  definable_strict_comparison order (L.definableFun_const _ F.zero_mem) (DefinableFun.proj L)

private theorem definable_implication {γ : Type*} {p q : (γ → ℝ) → Prop}
    (hp : A.Definable L {v | p v}) (hq : A.Definable L {v | q v}) :
    A.Definable L {v | p v → q v} := by
  classical
  convert hp.compl.union hq using 1
  ext v
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
  tauto

private theorem definable_exists_real {γ : Type*} {S : Set ((γ ⊕ Unit) → ℝ)}
    (hS : A.Definable L S) :
    A.Definable L {v : γ → ℝ | ∃ t : ℝ, Sum.elim v (fun _ => t) ∈ S} := by
  convert hS.exists_of_finite using 1
  ext v
  change (∃ t : ℝ, Sum.elim v (fun _ => t) ∈ S) ↔ ∃ u : Unit → ℝ, Sum.elim v u ∈ S
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨fun _ => t, ht⟩
  · rintro ⟨u, hu⟩
    have hconst : (fun _ : Unit => u ()) = u := by
      funext q
      cases q
      rfl
    exact ⟨u (), by simpa only [hconst] using hu⟩

private theorem definable_forall_real {γ : Type*} {S : Set ((γ ⊕ Unit) → ℝ)}
    (hS : A.Definable L S) :
    A.Definable L {v : γ → ℝ | ∀ t : ℝ, Sum.elim v (fun _ => t) ∈ S} := by
  convert hS.forall_of_finite using 1
  ext v
  change (∀ t : ℝ, Sum.elim v (fun _ => t) ∈ S) ↔ ∀ u : Unit → ℝ, Sum.elim v u ∈ S
  constructor
  · intro h u
    have hconst : (fun _ : Unit => u ()) = u := by
      funext q
      cases q
      rfl
    simpa only [hconst] using h (u ())
  · intro h t
    exact h (fun _ => t)

private theorem hasDerivAt_iff_epsilon_delta {f : ℝ → ℝ} {a d : ℝ} :
    HasDerivAt f d a ↔ ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ,
      t ≠ a → |t - a| < δ → |(f t - f a) / (t - a) - d| < ε := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  simp only [mem_compl_iff, mem_singleton_iff, Real.dist_eq, slope_fun_def_field]

/-- First-order definability of the graph of an ordinary partial derivative. The coordinate
`none` contains the proposed derivative and each `some j` contains the base input at `j`.
At a point without the indicated derivative the graph has an empty fiber. -/
theorem definable_hasCoordinateDerivAt {ι : Type*} [Finite ι] [DecidableEq ι]
    (F : DefinableFieldOperations L A) (order : A.Definable₂ L {p : ℝ × ℝ | p.1 < p.2})
    {f : (ι → ℝ) → ℝ} (hf : A.DefinableFun L f) (i : ι) :
    A.Definable L {q : Option ι → ℝ | HasDerivAt
      (fun t => f (Function.update (q ∘ some) i t)) (q none) (q (some i))} := by
  let ToleranceCoordinates := Option ι ⊕ Unit
  let RadiusCoordinates := ToleranceCoordinates ⊕ Unit
  let NearbyCoordinates := RadiusCoordinates ⊕ Unit
  let baseIndex (j : ι) : NearbyCoordinates := Sum.inl (Sum.inl (Sum.inl (some j)))
  let base (p : NearbyCoordinates → ℝ) (j : ι) := p (baseIndex j)
  let sample (p : NearbyCoordinates → ℝ) := p (Sum.inr ())
  let δ (p : NearbyCoordinates → ℝ) := p (Sum.inl (Sum.inr ()))
  let ε (p : NearbyCoordinates → ℝ) := p (Sum.inl (Sum.inl (Sum.inr ())))
  let candidate (p : NearbyCoordinates → ℝ) := p (Sum.inl (Sum.inl (Sum.inl none)))
  let moved (p : NearbyCoordinates → ℝ) := Function.update (base p) i (sample p)
  let movement (p : NearbyCoordinates → ℝ) := sample p - base p i
  let deviation (p : NearbyCoordinates → ℝ) := (f (moved p) - f (base p)) / movement p - candidate p
  have hbase : A.DefinableMap L base := fun j => DefinableFun.proj L (i := baseIndex j)
  have hsample : A.DefinableFun L sample := DefinableFun.proj L
  have hmoved : A.DefinableMap L moved := by
    intro j
    change A.DefinableFun L (fun p => Function.update (base p) i (sample p) j)
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using hsample
    · simpa only [Function.update_of_ne hj] using hbase j
  have hmovement : A.DefinableFun L movement :=
    definable_binary_comp (f := (· - ·)) F.sub hsample (hbase i)
  have hdeviation : A.DefinableFun L deviation := definable_binary_comp (f := (· - ·)) F.sub
    (definable_binary_comp (f := (· / ·)) F.div
      (definable_binary_comp (f := (· - ·)) F.sub (hf.comp hmoved) (hf.comp hbase)) hmovement)
    (DefinableFun.proj L)
  have hne : A.Definable L {p : NearbyCoordinates → ℝ | sample p ≠ base p i} :=
    (hsample.ofPred_eq (hbase i)).compl
  have hnear := definable_abs_comparison F order hmovement (show A.DefinableFun L δ from
    DefinableFun.proj L)
  have herror := definable_abs_comparison F order hdeviation (show A.DefinableFun L ε from
    DefinableFun.proj L)
  have htest := definable_implication hne (definable_implication hnear herror)
  have hallNearby := definable_forall_real (γ := RadiusCoordinates) htest
  have hsomeRadius := definable_exists_real (γ := ToleranceCoordinates)
    ((definable_positive_last (γ := ToleranceCoordinates) F order).inter hallNearby)
  have hcriterion := definable_forall_real (γ := Option ι)
    (definable_implication (definable_positive_last (γ := Option ι) F order) hsomeRadius)
  convert hcriterion using 1
  ext q
  change HasDerivAt (fun t => f (Function.update (q ∘ some) i t)) (q none) (q (some i)) ↔
    ∀ tolerance > 0, ∃ radius > 0, ∀ t : ℝ,
      t ≠ q (some i) → |t - q (some i)| < radius →
        |(f (Function.update (q ∘ some) i t) - f (q ∘ some)) / (t - q (some i)) - q none| < tolerance
  have hupdate : Function.update (q ∘ some) i (q (some i)) = q ∘ some :=
    Function.update_eq_self i (q ∘ some)
  simpa only [hupdate] using
    (hasDerivAt_iff_epsilon_delta (f := fun t => f (Function.update (q ∘ some) i t))
      (a := q (some i)) (d := q none))

/-- Lean's derivative gives zero at a point without a derivative. Its total function is
definable as well, so this lemma can be applied successively to mixed derivatives. -/
theorem definable_coordinateDeriv {ι : Type*} [Finite ι] [DecidableEq ι]
    (F : DefinableFieldOperations L A) (order : A.Definable₂ L {p : ℝ × ℝ | p.1 < p.2})
    {f : (ι → ℝ) → ℝ} (hf : A.DefinableFun L f) (i : ι) :
    A.DefinableFun L (fun q => deriv (fun t => f (Function.update q i t)) (q i)) := by
  let G : Set (Option ι → ℝ) := {q | HasDerivAt
    (fun t => f (Function.update (q ∘ some) i t)) (q none) (q (some i))}
  have hG : A.Definable L G := definable_hasCoordinateDerivAt F order hf i
  let coordinates : Option ι → ι ⊕ Unit
    | none => Sum.inr ()
    | some j => Sum.inl j
  have hsome : A.Definable L {q : ι → ℝ | ∃ d, HasDerivAt
      (fun t => f (Function.update q i t)) d (q i)} := by
    simpa only [Set.preimage, Set.mem_ofPred_eq, G, coordinates, Function.comp_def,
      Sum.elim_inl, Sum.elim_inr] using definable_exists_real (hG.preimage_comp coordinates)
  have hsome' : A.Definable L {q : Option ι → ℝ | ∃ d, HasDerivAt
      (fun t => f (Function.update (q ∘ some) i t)) d (q (some i))} := hsome.preimage_comp some
  have hzero : A.Definable L {q : Option ι → ℝ | q none = 0} :=
    (DefinableFun.proj L).ofPred_eq_const F.zero_mem
  change A.Definable L {q : Option ι → ℝ |
    deriv (fun t => f (Function.update (q ∘ some) i t)) (q (some i)) = q none}
  convert hG.union (hsome'.compl.inter hzero) using 1
  ext q
  let slice := fun t => f (Function.update (q ∘ some) i t)
  let base := q (some i)
  change deriv slice base = q none ↔ HasDerivAt slice (q none) base ∨
    ((¬ ∃ d, HasDerivAt slice d base) ∧ q none = 0)
  constructor
  · intro hvalue
    by_cases hdiff : DifferentiableAt ℝ slice base
    · exact Or.inl (by
        rw [← hvalue]
        exact hdiff.hasDerivAt)
    · exact Or.inr ⟨fun ⟨_, hd⟩ => hdiff hd.differentiableAt,
        hvalue.symm.trans (deriv_zero_of_not_differentiableAt hdiff)⟩
  · rintro (hd | ⟨hn, hz⟩)
    · exact hd.deriv
    · exact (deriv_zero_of_not_differentiableAt (fun hd => hn ⟨_, hd.hasDerivAt⟩)).trans hz.symm

end MatrixComplexity.MatrixProductVerification
