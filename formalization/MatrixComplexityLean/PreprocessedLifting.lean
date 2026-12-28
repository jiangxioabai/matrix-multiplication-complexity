import MatrixComplexityLean.RegularCells
import MatrixComplexityLean.TameRelations
import MatrixComplexityLean.LiftedProjectionRank
import MatrixComplexityLean.PreprocessedExceptionalKeys

/-!
# The lifting principle (Theorem 4.2)

It suffices to select parameters for the projected score identity.
Neither the auxiliary values nor the target need to be selected. We
allow projections of *any* registers, not only exp inputs and log outputs.
The derivative tensor can be tested on arbitrary finite lists of directions.
-/

noncomputable section

namespace MatrixComplexity.PreprocessedAttention

open FirstOrder MatrixProductVerification AnalyticRank ReverseCompiler
  CircuitTopology BilinearAlgorithms Tame Set MeasureTheory Filter
open scoped Topology

variable {L : Language.{0,0}} [L.Structure ℝ]
  {X Y O C I J : Type} [Fintype X] [Fintype Y] [Fintype O] [Fintype C] {n r : ℕ}
  {x : Vec X} {U : Set (Vec X)} {Θ : Set (Vec Y)} {p : ScoreMap X Y O}

/-- Definability in arbitrary real coordinates, including repeated variables. -/
def ScoreDef (L : Language.{0,0}) [L.Structure ℝ] (p : ScoreMap X Y O) : Prop :=
  ∀ {Z : Type} (y : Vec Z → Vec Y) (q : Vec Z → Vec X), DefinableMap L univ y →
    DefinableMap L univ q → ∀ o, DefinableFun L univ (fun z => p (y z) (q z) o)

theorem projects_form (F : ExpField L) (hp : ScoreDef L p)
    (hU : Definable univ L U) (P : Source (X ⊕ C) n) (B : O → Fin n → ℚ) :
    Form L fun z : Vec (Y ⊕ C) => Projects p x U P B (z ∘ Sum.inl) (z ∘ Sum.inr) := by
  apply Form.and
  · apply source_regular F P
    intro i
    cases i with
    | inl a => exact L.definableFun_const _ (mem_univ _)
    | inr a => exact DefinableFun.proj L
  · apply Form.forallVec
    let Z := (Y ⊕ C) ⊕ X
    let y (z : Vec Z) := fun i => z (.inl (.inl i))
    let c (z : Vec Z) := fun i => z (.inl (.inr i))
    let q (z : Vec Z) := fun i => z (.inr i)
    have hy : DefinableMap L univ y := fun _ => DefinableFun.proj L
    have hq : DefinableMap L univ q := fun _ => DefinableFun.proj L
    have hx : DefinableMap L univ (fun _ : Vec Z => x) :=
      fun _ => L.definableFun_const _ (mem_univ _)
    have hf : DefinableMap L univ (fun z => Sum.elim (q z) (c z)) := by
      rintro (i|i) <;> exact DefinableFun.proj L
    have hg : DefinableMap L univ (fun z => Sum.elim x (c z)) := by
      rintro (i|i)
      · exact L.definableFun_const _ (mem_univ _)
      · exact DefinableFun.proj L
    apply Form.imp (show Form L (fun z => q z ∈ U) from hU.preimage_map hq)
    apply Form.all
    intro o
    apply Form.eq (definable_binary_comp F.ops.sub (hp y q hy hq o) (hp y _ hy hx o))
    apply F.finsum
    intro i
    exact definable_binary_comp F.ops.mul (L.definableFun_const _ (mem_univ _))
      (definable_binary_comp F.ops.sub (source_def F P hf i) (source_def F P hg i))

def HardMixed (p : ScoreMap X Y O) (Θ : Set (Vec Y)) (x : Vec X)
    (l : I → Vec X) (d : J → Vec Y) (r : ℕ) : Prop :=
  ∀ y ∈ Θ, ∀ m : ℕ, CoefficientRankAtMost (mixedScore p x y l d) m → r ≤ m

theorem fixed_projection_null (F : ExpField L) (om : OMinimal L)
    (hp : ScoreDef L p) (hΘ : Definable univ L Θ) (hU : Definable univ L U) (hx : U ∈ 𝓝 x)
    {l : I → Vec X} {d : J → Vec Y} (hh : HardMixed p Θ x l d r)
    (P : Source (X ⊕ C) n) (B : O → Fin n → ℚ) (hs : 2 * P.toProgram.arithmeticCount < r) :
    volume {y | ∃ c, y ∈ Θ ∧ Projects p x U P B y c} = 0 := by
  apply (Tame.Regular.cells F om).null_if_no_section
  · exact Form.and (hΘ.preimage_comp Sum.inl) (projects_form F hp hU P B)
  · intro V g ho hv hg
    obtain ⟨y,hy⟩ := hv
    exact hs.not_ge (hh y (hg y hy).1.1 _ (projected_family_rank hx (ho.mem_nhds hy) P B g
      (hg y hy).2 (fun z hz => (hg z hz).1.2) l d))

def HasProjection (p : ScoreMap X Y O) (x : Vec X) (U : Set (Vec X)) (y : Vec Y)
    (P : Source X n) : Prop :=
  ∃ B : O → Fin n → ℚ, ∀ q ∈ U, ∀ o, p y q o - p y x o = ∑ i, (B o i:ℝ) *
    (P.toProgram.eval q i - P.toProgram.eval x i)

/-- Theorem 4.2. The predicate can include arbitrary existential
parameters, such as the values or the output ports. A uniform projection
matrix is not assumed. Only pointwise existence on a neighborhood is used. -/
theorem lifting_principle (F : ExpField L) (om : OMinimal L)
    (hp : ScoreDef L p) (hΘ : Definable univ L Θ) (hx : U ∈ 𝓝 x)
    {l : I → Vec X} {d : J → Vec Y} (hh : HardMixed p Θ x l d r)
    (admissible : (n : ℕ) → Vec Y → Source X n → Prop)
    (recover : ∀ n y (P : Source X n), y ∈ Θ → admissible n y P →
      P.toProgram.StandardRegularAt x ∧ HasProjection p x U y P) :
    volume {y | y ∈ Θ ∧ ∃ (n : ℕ) (P : Source X n),
      2*P.toProgram.arithmeticCount < r ∧ admissible n y P} = 0 := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hx
  let W := Metric.closedBall x δ
  have hw : Definable univ L W := F.closedBox x δ hδ.le
  have hn : W ∈ 𝓝 x := Metric.closedBall_mem_nhds x hδ
  let bad (n : ℕ) (t : patterns (X ⊕ Fin n) n) (B : O → Fin n → ℚ) :=
    {y | 2*t.val.toProgram.arithmeticCount < r ∧ ∃ c, y ∈ Θ ∧ Projects p x W t.val B y c}
  have hz : volume (⋃ n, ⋃ t, ⋃ B, bad n t B) = 0 := by
    apply measure_iUnion_null
    intro n
    letI : Finite (patterns (X ⊕ Fin n) n) := (patterns_finite _).to_subtype
    apply measure_iUnion_null
    intro t
    apply measure_iUnion_null
    intro B
    by_cases h : 2*t.val.toProgram.arithmeticCount < r
    · exact measure_mono_null (fun _ hy => hy.2) (fixed_projection_null F om hp hΘ hw hn hh t.val B h)
    · simp [bad,h]
  apply measure_mono_null _ hz
  rintro y ⟨hy,n,P,hs,ha⟩
  obtain ⟨hr,B,hB⟩ := recover n y P hy ha
  let t : patterns (X ⊕ Fin n) n := ⟨cacheParametrizedSource P,lift_in_patterns P id⟩
  refine mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨B,?_,savedGateConstants P,hy,?_,?_⟩⟩⟩
  · change 2 * (liftCacheSlots P id).toProgram.arithmeticCount < r
    rwa [liftCacheSlots_arithmeticCount]
  · exact (plug_regular (cacheParametrizedSource P) _ x).mp (by rw [plug_restore]; exact hr)
  · intro q hq o
    dsimp only [t]
    rw [cacheParametrizedSource_eval_saved,cacheParametrizedSource_eval_saved]
    exact hB q (hsub hq) o

/-- The real exponential instance of Theorem 4.2. Both definability
hypotheses are parametric in the presentation of the expansion. -/
theorem lifting_of_wilkie (wilkie : Wilkie)
    (hp : ∀ (M : Language.{0,0}) [M.Structure ℝ], ExpField M → OMinimal M → ScoreDef M p)
    (hΘ : ∀ (M : Language.{0,0}) [M.Structure ℝ], ExpField M → OMinimal M → Definable univ M Θ)
    (hx : U ∈ 𝓝 x) {l : I → Vec X} {d : J → Vec Y} (hh : HardMixed p Θ x l d r)
    (admissible : (n : ℕ) → Vec Y → Source X n → Prop)
    (recover : ∀ n y (P : Source X n), y ∈ Θ → admissible n y P →
      P.toProgram.StandardRegularAt x ∧ HasProjection p x U y P) :
    volume {y | y ∈ Θ ∧ ∃ (n : ℕ) (P : Source X n),
      2*P.toProgram.arithmeticCount < r ∧ admissible n y P} = 0 := by
  obtain ⟨M,inst,F,o⟩ := wilkie
  exact lifting_principle F o (hp M F o) (hΘ M F o) hx hh admissible recover

end MatrixComplexity.PreprocessedAttention
