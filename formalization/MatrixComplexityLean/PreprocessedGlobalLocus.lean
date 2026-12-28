import MatrixComplexityLean.RegularCells
import MatrixComplexityLean.PreprocessedLocalBound

/-! # The definable exceptional locus for global admissibility -/

noncomputable section

namespace MatrixComplexity.PreprocessedAttention

open FirstOrder MatrixProductVerification AnalyticRank ReverseCompiler
  CircuitTopology Tame Functional CircuitWork Set MeasureTheory

variable {L : Language.{0,0}} [L.Structure ℝ] {b n d s : ℕ}
  {X Y O : Type} [Fintype X] [Fintype Y] [Fintype O]

theorem global_eac_form (F : ExpField L) {p : ScoreMap X Y O} (hp : ScoreDef L p) (s : ℕ) :
    Form L fun y => EAC univ (p y) s := by
  let test (t : Shape X O s) (y : Vec Y) :=
    t.2.1.val.toProgram.arithmeticCount ≤ s ∧
      ∃ c : Vec (Fin t.1.val), ∀ x : Vec X,
        t.2.1.val.toProgram.StandardRegularAt (Sum.elim x c) ∧
          ∀ o, t.2.1.val.toProgram.eval (Sum.elim x c) (t.2.2 o) = p y x o
  have h (t : Shape X O s) : Form L (test t) := by
    apply Form.and (Form.const _ _)
    apply Form.existsVec
    apply Form.forallVec
    let Z := (Y ⊕ Fin t.1.val) ⊕ X
    let i (z : Vec Z) := Sum.elim (z ∘ Sum.inr) (fun a => z (.inl (.inr a)))
    have hi : DefinableMap L univ i := by rintro (a|a) <;> exact DefinableFun.proj L
    apply Form.and (source_regular F _ hi)
    apply Form.all
    intro o
    exact Form.eq (source_def F _ hi (t.2.2 o))
      (hp (fun z : Vec Z => fun a => z (.inl (.inl a))) (fun z => z ∘ Sum.inr)
        (fun _ => DefinableFun.proj L) (fun _ => DefinableFun.proj L) o)
  apply (Form.any h).iff_of
  intro y
  constructor
  · rintro ⟨t,hs,c,he⟩
    let P := t.2.1.val
    refine ⟨⟨_,(plug c P).toProgram,t.2.2⟩,?_,by simp,?_⟩
    · exact (plug_cost P c).le.trans hs
    · intro x _
      exact ⟨(plug_regular _ _ _).mpr (he x).1,funext fun o =>
        (congrFun (plug_eval P c x) _).trans ((he x).2 o)⟩
  · rintro ⟨c,hc,_,he⟩
    obtain ⟨P,hP⟩ := exists_source_of_standardRegularAt c.program 0 (he 0 trivial).1
    have hs : P.toProgram.arithmeticCount ≤ s := by rw [hP]; exact hc
    obtain ⟨t,u,ht,hr,hv⟩ := bounded_shape P c.port hs
    refine ⟨t,ht,u,fun x => ⟨hr x ?_,fun o => (hv x o).trans ?_⟩⟩
    · rw [hP]; exact (he x trivial).1
    · rw [hP]; exact congrFun (he x trivial).2 o

def cacheReadout (b n d : ℕ) (y : Vec ((Fin (n+1) × Fin (d+1)) ⊕ Fin (n+1))) :=
  answer b (y ∘ Sum.inl) (y ∘ Sum.inr)

theorem readout_def (F : ExpField L) (b n d : ℕ) : ScoreDef L (cacheReadout b n d) := by
  intro Z y q hy hq i
  let k (z : Vec Z) : Keys n d := y z ∘ Sum.inl
  have he (j : Fin (n+1)) : DefinableFun L univ
      (fun z => Real.exp (absoluteScore (k z) i j (q z))) := by
    apply dexp F
    simp only [absoluteScore,Matrix.mul_apply,Matrix.transpose_apply,keyMatrix,queries,k,Function.comp_apply]
    exact F.finsum _ fun a => definable_binary_comp F.ops.mul (hq (i,a)) (hy (.inl (j,a)))
  simp only [cacheReadout,answer_ratio]
  exact definable_binary_comp F.ops.div
    (F.finsum _ fun j => definable_binary_comp F.ops.mul (hy (.inr j)) (he j)) (F.finsum _ he)

def globalViolations (b n d : ℕ) : Set (Keys n d) :=
  {k | ∃ v : Fin (n+1) → ℝ, (∃ i j, v i ≠ v j) ∧
    ∃ s, 2*s < rectRank b (d+1) n ∧ EAC univ (answer b k v) s}

theorem globalViolations_def (F : ExpField L) (b n d : ℕ) :
    Definable univ L (globalViolations b n d) := by
  let r := rectRank b (d+1) n
  let Test (k : Keys n d) (v : Fin (n+1) → ℝ) :=
    (∃ i j, v i ≠ v j) ∧ ∃ t : Fin r, 2*t.val < r ∧ EAC univ (answer b k v) t.val
  have h : Form L (fun k => ∃ v, Test k v) := by
    apply Form.existsVec
    apply Form.and
    · apply Form.any
      intro i
      apply Form.any
      intro j
      exact Form.ne (DefinableFun.proj L) (DefinableFun.proj L)
    · apply Form.any
      intro t
      exact Form.and (Form.const L _) (global_eac_form F (readout_def F b n d) t.val)
  change Form L (fun k => k ∈ globalViolations b n d)
  apply h.iff_of
  intro k
  constructor
  · rintro ⟨v,hv,t,ht,he⟩
    exact ⟨v,hv,t.val,ht,he⟩
  · rintro ⟨v,hv,t,ht,he⟩
    exact ⟨v,hv,⟨t,show t < r by dsimp [r]; omega⟩,ht,he⟩

/-- Theorem 2.2, final assertion. Definability holds in every
o-minimal presentation of the real exponential field. -/
theorem global_exceptional_set (wilkie : Wilkie)
    (b n d : ℕ) :
    ∃ Z : Set (Keys n d), globalViolations b n d ⊆ Z ∧
      IsClosed Z ∧ IsNowhereDense Z ∧ volume Z = 0 ∧
      ∀ (L : Language.{0,0}) [L.Structure ℝ], ExpField L → OMinimal L → Definable univ L Z := by
  obtain ⟨S,hS,hl⟩ := uniform_local_lower wilkie n d
  let E := globalViolations b n d
  have hnull : volume E = 0 := by
    refine measure_mono_null ?_ hS
    rintro k ⟨v,hv,s,hs,he⟩
    by_contra hk
    exact hs.not_ge (hl k hk b v hv univ isOpen_univ univ_nonempty s he)
  obtain ⟨L,inst,F,om⟩ := wilkie
  have hz := (Tame.Regular.cells F om).small E (globalViolations_def F b n d)
    (volume.interior_eq_empty_of_null hnull)
  refine ⟨closure E,subset_closure,isClosed_closure,?_,hz,fun M _ G o =>
    (Tame.Regular.cells G o).closure_def E (globalViolations_def G b n d)⟩
  unfold IsNowhereDense
  rw [closure_closure]
  exact volume.interior_eq_empty_of_null hz

end MatrixComplexity.PreprocessedAttention
