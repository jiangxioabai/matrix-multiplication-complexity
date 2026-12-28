import MatrixComplexityLean.RegularTopology

/-! # Generic continuity by countable coverings of the range -/

noncomputable section
namespace MatrixComplexity.Tame.Regular

open FirstOrder MatrixProductVerification AnalyticRank Set Filter
open scoped Topology ContDiff

variable {L : Language.{0,0}} [L.Structure ℝ] {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- The points at which a property holds contain a dense open set. -/
def Generic (p : Vec X → Prop) : Prop :=
  ∀ U : Set (Vec X), IsOpen U → U.Nonempty →
    ∃ V : Set (Vec X), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ∀ x ∈ V, p x

variable {p q : Vec X → Prop}

theorem Generic.mono (hp : Generic p) (h : ∀ x, p x → q x) : Generic q := by
  intro U ho hn
  obtain ⟨V,hv,hne,hs,hh⟩ := hp U ho hn
  exact ⟨V,hv,hne,hs,fun x hx => h x (hh x hx)⟩

theorem Generic.and (hp : Generic p) (hq : Generic q) : Generic fun x => p x ∧ q x := by
  intro U ho hn
  obtain ⟨V,hv,hne,hs,hh⟩ := hp U ho hn
  obtain ⟨W,hw,hw',h',hk⟩ := hq V hv hne
  exact ⟨W,hw,hw',h'.trans hs,fun x hx => ⟨hh _ (h' hx),hk _ hx⟩⟩

theorem Generic.all {p : Y → Vec X → Prop} (h : ∀ i, Generic (p i)) :
    Generic fun x => ∀ i, p i x := by
  classical
  have ha (s : Finset Y) : Generic fun x => ∀ i ∈ s, p i x := by
    induction s using Finset.induction_on with
    | empty => exact fun U ho hn => ⟨U,ho,hn,Subset.rfl,by simp⟩
    | @insert i s _ ih =>
      apply ((h i).and ih).mono
      intro x hx
      simpa using hx
  simpa using ha Finset.univ

theorem Generic.inner (h : Generic p) : Generic fun x => x ∈ interior {x | p x} := by
  intro U ho hn
  obtain ⟨V,hv,hne,hs,hh⟩ := h U ho hn
  exact ⟨V,hv,hne,hs,fun x hx => mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hv.mem_nhds hx) (fun _ hy => hh _ hy))⟩

theorem generic_of_dense (d : Homogeneous L X) (hp : Form L p)
    (h : ∀ U : Set (Vec X), IsOpen U → U.Nonempty → ∃ x ∈ U, p x) : Generic p := by
  intro U ho hn
  obtain ⟨V,hv,hn',hs,hc⟩ := d p hp U ho hn
  obtain ⟨a,ha,hp'⟩ := h V hv hn'
  exact ⟨V,hv,hn',hs,fun x hx => (hc _ hx a ha).mpr hp'⟩

theorem generic_cont (F : ExpField L) (o : OMinimal L) {f : Vec X → ℝ} (hf : Fn L f) :
    Generic fun x => ContinuousAt f x := by
  have d := homogeneous F o X
  apply generic_of_dense d (continuous_form F hf)
  intro U ho hn
  by_contra bad
  let P (n : ℕ) (x : Vec X) := ¬ ∀ᶠ y in 𝓝 x, dist (f y) (f x) < step n
  have hp (n) : Form L (P n) :=
    (small_variation F hf (u:=id) (fun i => coord L i) (val L (step n))).neg
  have hbad (x) (hx : x ∈ U) : ∃ n, P n x := by
    by_contra h
    apply bad
    refine ⟨x,hx,Metric.tendsto_nhds.mpr ?_⟩
    intro ε hε
    obtain ⟨n,h'⟩ := step_small hε
    have hh : ∀ᶠ y in 𝓝 x, dist (f y) (f x) < step n := by
      by_contra hn'
      exact h ⟨n,hn'⟩
    exact hh.mono (fun y hy => hy.trans h')
  obtain ⟨n,V,hv,hv',_,hbad'⟩ := d.cover P hp ho hn hbad
  let Q (a : ℚ) (x : Vec X) := dist (f x) (a:ℝ) < step n/2
  have hq (a) : Form L (Q a) := near F hf (val L (a:ℝ)) (val L _)
  have hc (x) (_ : x ∈ V) : ∃ a, Q a x := by
    have ht := step_pos n
    obtain ⟨q,hq',hq''⟩ := exists_rat_btwn (show f x-step n/2 < f x by linarith)
    exact ⟨q,by unfold Q; rw [Real.dist_eq,abs_lt]; constructor <;> linarith⟩
  obtain ⟨a,W,hw,⟨x,hx⟩,hs,hh⟩ := d.cover Q hq hv hv' hc
  apply hbad' x (hs hx)
  filter_upwards [hw.mem_nhds hx] with y hy
  have h1 := hh x hx
  have h2 := hh y hy
  unfold Q at h1 h2
  linarith [dist_triangle_right (f y) (f x) (a:ℝ)]

end MatrixComplexity.Tame.Regular
