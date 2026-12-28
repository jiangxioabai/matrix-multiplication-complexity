import MatrixComplexityLean.RegularBaire

/-! # A definable two-coloring is constant on a smaller open set -/

noncomputable section
namespace MatrixComplexity.Tame.Regular

open FirstOrder MatrixProductVerification AnalyticRank Set Filter
open scoped Topology ContDiff

variable {L : Language.{0,0}} [L.Structure ℝ] {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def step (n : ℕ) : ℝ := 1/(n+1:ℝ)
theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity
theorem step_small {ε : ℝ} (h : 0 < ε) : ∃ n, step n < ε :=
  exists_nat_one_div_lt h

theorem short {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] (0:ℝ), p t) :
    ∃ n, ∀ t ∈ Ioo 0 (step n), p t := by
  obtain ⟨a,ha,hsub⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp h
  obtain ⟨n,hn⟩ := step_small ha
  exact ⟨n,fun t ht => hsub ⟨ht.1,ht.2.trans hn⟩⟩

def front {n : ℕ} (a : ℝ) (x : Vec (Fin n)) : Vec (Fin (n+1)) := Fin.cons a x

variable {n : ℕ}

@[simp] theorem front_zero (a : ℝ) (x : Vec (Fin n)) : front a x 0 = a := rfl
@[simp] theorem front_next (a : ℝ) (x : Vec (Fin n)) (i : Fin n) : front a x i.succ = x i :=
  Fin.cons_succ _ _ _
@[simp] theorem front_tail (x : Vec (Fin (n+1))) : front (x 0) (x ∘ Fin.succ) = x := by
  funext i
  cases i using Fin.cases <;> simp

theorem front_cont : Continuous (fun p : ℝ × Vec (Fin n) => front p.1 p.2) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_fst
  | succ j =>
    simp only [front_next]
    exact (continuous_apply j).comp continuous_snd

theorem front_def {a : Vec X → ℝ} {y : Vec X → Vec (Fin n)}
    (ha : Fn L a) (hy : DefinableMap L univ y) :
    DefinableMap L univ fun q => front (a q) (y q) := by
  intro i
  cases i using Fin.cases with
  | zero => exact ha
  | succ j => simp only [front_next]; exact hy j

theorem next_color (F : ExpField L) (o : OMinimal L) (d : Homogeneous L (Fin n)) :
    Homogeneous L (Fin (n+1)) := by
  intro p hp U ho hn
  obtain ⟨u,hu⟩ := hn
  let b := u 0
  obtain ⟨I,W,hi,hb,hw,hm,hsub⟩ := mem_nhds_prod_iff'.mp
    ((ho.preimage front_cont).mem_nhds (show (b,u ∘ Fin.succ) ∈
      (fun q => front q.1 q.2) ⁻¹' U by change front (u 0) _ ∈ U; simpa))
  let R (l : Bool × ℕ) (x : Vec (Fin n)) :=
    ∀ t ∈ Ioo 0 (step l.2), b+t ∈ I ∧ (p (front (b+t) x) ↔ l.1 = true)
  let S (l : Bool × ℕ) (x : Vec (Fin n)) :=
    ∀ t ∈ Ioo 0 (step l.2), p (front (b+t) x) ↔ l.1 = true
  let T (l : Bool × ℕ) := ∀ t ∈ Ioo 0 (step l.2), b+t ∈ I
  have hR (l) : Form L (R l) := by
    have hs : Form L (S l) := by
      apply allR
      apply Form.imp
      · exact (smaller F (val L 0) (coord L (X:=Fin n ⊕ Unit) (.inr ()))).and
          (smaller F (coord L (X:=Fin n ⊕ Unit) (.inr ())) (val L (step l.2)))
      have hd := hp.pull (front_def (plus F (val L b) (coord L (X:=Fin n ⊕ Unit) (.inr ())))
        (y:=fun q => q ∘ Sum.inl) (fun j => coord L (X:=Fin n ⊕ Unit) (.inl j)))
      cases hl : l.1
      · exact hd.neg.iff_of fun _ => by simp [hl]
      · exact hd.iff_of fun _ => by simp [hl]
    exact ((Form.const L (T l)).and hs).iff_of fun _ =>
      ⟨fun h t ht => ⟨h.1 t ht,h.2 t ht⟩, fun h => ⟨fun t ht => (h t ht).1,fun t ht => (h t ht).2⟩⟩
  have hv (x) (_ : x ∈ W) : ∃ l, R l x := by
    have hq : ∀ᶠ t in 𝓝[>] (0:ℝ), b+t ∈ I := by
      have hh : Tendsto (fun t : ℝ => b+t) (𝓝[>] 0) (𝓝 b) := by
        simpa using (show Tendsto (fun t : ℝ => b+t) (𝓝[>] 0) (𝓝 (b+0)) from
          tendsto_const_nhds.add nhdsWithin_le_nhds)
      exact hh (hi.mem_nhds hb)
    have hd := hp.pull (front_def (plus F (val L b) (coord L ()))
      (y:=fun _ => x) (fun j => val L (x j)))
    rcases o.stabilizes {t | p (front (b+t) x)} hd with h|h
    · obtain ⟨m,h'⟩ := short (hq.and h)
      exact ⟨(true,m),fun t ht => ⟨(h' t ht).1,iff_of_true (h' t ht).2 rfl⟩⟩
    · obtain ⟨m,h'⟩ := short (hq.and h)
      exact ⟨(false,m),fun t ht => ⟨(h' t ht).1,iff_of_false (h' t ht).2 (by simp)⟩⟩
  obtain ⟨l,V,hV,⟨a,ha⟩,hvw,hv'⟩ := d.cover R hR hw ⟨_,hm⟩ hv
  let D : Set (Vec (Fin (n+1))) := {x | x 0-b ∈ Ioo 0 (step l.2) ∧ x ∘ Fin.succ ∈ V}
  have hD : IsOpen D := (isOpen_Ioo.preimage ((continuous_apply 0).sub continuous_const)).inter
    (hV.preimage (continuous_pi fun j => continuous_apply j.succ))
  obtain ⟨t,ht⟩ := exists_between (step_pos l.2)
  have hd : front (b+t) a ∈ D := by
    change front _ _ 0 - b ∈ Ioo _ _ ∧ front _ _ ∘ Fin.succ ∈ V
    simpa [Function.comp_def] using And.intro ht ha
  have hs (x) (hx : x ∈ D) : x 0 ∈ I ∧ (p x ↔ l.1 = true) := by
    simpa using hv' _ hx.2 _ hx.1
  refine ⟨D,hD,⟨_,hd⟩,?_,fun x hx y hy => (hs x hx).2.trans (hs y hy).2.symm⟩
  intro x hx
  have hm' : front (x 0) (x ∘ Fin.succ) ∈ U := hsub (a:=(x 0,x ∘ Fin.succ)) ⟨(hs x hx).1,hvw hx.2⟩
  simpa using hm'

theorem homogeneous (F : ExpField L) (o : OMinimal L) (X : Type) [Fintype X] :
    Homogeneous L X := by
  have h (n : ℕ) : Homogeneous L (Fin n) := by
    induction n with
    | zero =>
      intro p hp U ho hn
      exact ⟨U,ho,hn,Subset.rfl,fun x _ y _ => by rw [Subsingleton.elim x y]⟩
    | succ n ih => exact next_color F o ih
  exact (h _).transfer (Fintype.equivFin X).symm

end MatrixComplexity.Tame.Regular
