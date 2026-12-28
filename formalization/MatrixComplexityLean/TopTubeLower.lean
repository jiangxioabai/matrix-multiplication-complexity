import MatrixComplexityLean.TopTubeRank

/-! # Thin tubes over arbitrary dense promises -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


variable {T : Tensor I J L} {tree : ArithmeticDecisionTree X 0}
  {D : Set (Data X)} {s : ℕ} {F : Data X → Data Y}

/-- Only strict decisions at the center and in the outer annulus
are needed. The input may have an arbitrary dense promise. -/
def TubeTest (T : Tensor I J L) (F : Data X → Data Y)
    (w : X → Wire (Triple I J L)) (speed : Data X) (p : Data Y → Prop) :=
  ∃ U : Set (Data (I ⊕ J)), ∃ E : Set (Data X),
    IsOpen U ∧ U.Nonempty ∧ IsOpen E ∧ E.Nonempty ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u ∈ U, ∀ a ∈ E,
      let f := shifted w speed u t a
      let y := joinedValue T u
      (∀ᶠ x in 𝓝 (f y), p (F x)) ∧
      ∀ z, dist z y ≤ 8*t → 4*t < dist z y → ∀ᶠ x in 𝓝 (f z), ¬p (F x)

theorem perturb_open {w : X → Wire (A ⊕ L)} {speed : Data X} {t : ℝ} (ht : 0 < t)
    (u : Data A) (y : Data L) : IsOpenMap (fun a => shifted w speed u t a y) := by
  let h : Data X ≃ₜ Data X := ((Homeomorph.smulOfNeZero (t*t)
    (mul_pos ht ht).ne').trans (Homeomorph.addLeft (t • speed))).trans
      (Homeomorph.addLeft (Wire.encode w u y))
  exact h.isOpenMap

theorem tube_lower [Fintype Y] (wilkie : Wilkie)
    (hd : Dense D) (hs : Solves tree D F) (hf : FiniteOutput F)
    (hw : Within tree D ArithmeticPath.work s)
    {w : X → Wire (Triple I J L)} {speed : Data X} {p : Data Y → Prop}
    (test : TubeTest T F w speed p) : Border T (12 * s) := by
  classical
  obtain ⟨M,inst,E,om⟩ := wilkie
  obtain ⟨U,V,ho,hn,hv,hne,hgood⟩ := test
  let A := (tree.paths .empty []).toFinset.filter (fun P => P.work ≤ s ∧ ∃ x, Safe P x)
  let R := fun i : A => tubeRel T w speed i.val
  have hR (i : A) := tube_form E T w speed i.val (Finset.mem_filter.mp i.property).2.2
  have hcover : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y, Sum.elim x y ∈ U → ∀ v : Data L,
      ∀ B : Set (Data X), IsOpen B → B.Nonempty → B ⊆ V →
      ∃ a ∈ B, ∃ i z, R i (pack (x,y,Sum.elim v a) t) z := by
    filter_upwards [hgood,self_mem_nhdsWithin] with t ht ht'
    have ht0 : 0 < t := ht'
    intro x y hu v B hB hb hBv
    let u := Sum.elim x y
    let z₀ := joinedValue T u
    let f := fun a => shifted w speed u t a z₀
    have hf' : IsOpen (f '' B) := perturb_open ht0 _ _ _ hB
    obtain ⟨P,hP,hcost,o,b,q,⟨a,ha,rfl⟩,h0,hq,hone⟩ :=
      open_sheet hd hs hf hw hf' (hb.image _)
    have good := ht u hu a (hBv ha)
    have hp : p b := (hone _ h0 hq) ▸ good.1.self_of_nhds
    have hout (z) (hz : z ∈ Metric.closedBall z₀ (2 * (4*t)))
        (hz' : shifted w speed u t a z ∈ Sheet P o b) : dist z z₀ ≤ 4*t := by
      by_contra! h
      have he : dist z z₀ ≤ 8*t := by
        rw [Metric.mem_closedBall] at hz
        linarith
      have hbad := good.2 _ he h
      obtain ⟨r,hr,hr',hneg⟩ := ((mem_closure_iff_frequently.mp (hd _)).and_eventually
        (Filter.Eventually.and (show ∀ᶠ q in 𝓝 (shifted w speed u t a z), q ∈ Sheet P o b from
          isOpen_interior.mem_nhds hz') hbad)).exists
      exact hneg (by rw [hone _ hr' hr]; exact hp)
    obtain ⟨z,hz,hreg,hmin⟩ := sheet_minimum _ (shifted_cont w speed u t a) z₀ h0
      (4*t) (by positivity) hout v
    let i : A := ⟨P,Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr hP,hcost,_,hreg⟩⟩
    exact ⟨a,ha,i,z,hz,hreg,hmin⟩
  obtain ⟨a,g,U₁,U₂,W,hg,h₁,h₂,hW,hbox,hstrip⟩ := choose_strip E om R hR ho hn hv hne hcover
  let sel (x : Data I) (y : Data J) (v : Data L) (t : ℝ) := g (pack (x,y,v) t)
  refine mem_rankClosure_of_positive_smooth_strip sel T (12*s) U₁ U₂ W h₁ h₂ hW hbox
    ?_ (hstrip.mono fun t ht x hx y hy v hv => (ht x hx y hy v hv).1) ?_ ?_
  · intro x hx y hy v hw k
    have h : Tendsto (sel x y v) (𝓝[>] (0:ℝ)) (𝓝 (bilinearValue T x y)) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [hstrip,Ioo_mem_nhdsGT (show 0 < ε/4 by positivity)] with t ht he
      obtain ⟨i,hi⟩ := (ht x hx y hy v hw).2
      exact lt_of_le_of_lt hi.self_of_nhds.1 (show 4*t < ε by linarith [he.2])
    exact tendsto_pi_nhds.mp h k
  · filter_upwards [hstrip] with t ht
    intro x hx y hy v hw
    obtain ⟨i,hi⟩ := (ht x hx y hy v hw).2
    have hn := (h₁.prod (h₂.prod hW)).mem_nhds
      (show (x,y,v) ∈ U₁ ×ˢ (U₂ ×ˢ W) from ⟨hx,hy,hw⟩)
    have hm := barrier_point T w speed i.val t a sel x y v
      (Filter.Eventually.mono hn (fun _ h => (ht _ h.1 _ h.2.1 _ h.2.2).1)) hi
    obtain ⟨ι,S,u,v',l,hc,he⟩ := hm
    exact ⟨ι,S,u,v',l,hc.trans (Nat.mul_le_mul_left _
      (Finset.mem_filter.mp i.property).2.1),he⟩
  · intro _ q e sign ε
    exact E.stable_gap om hg T q.val.1 q.val.2.1 q.val.2.2 e sign ε

end MatrixComplexity.BatchedTop1
