import MatrixComplexityLean.LogFormsReal
import MatrixComplexityLean.TrafficProjection
import MatrixComplexityLean.TrafficProducts

/-! # Propagation through a schedule with arbitrary overwrites and recomputation -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

open AttentionPrecision (att mean value)
variable [Fintype X] [Field K] [Algebra ℝ K] {A : Chart (univ : Set (Data X)) K} {D : Derivation ℝ K K}
  {θ : Scalar X →ₗ[ℚ] ℝ} {S R : State X O} {q : Task X O}

theorem freeze (h : Run q (initial X O) R t) (hu : q.domain = univ)
    (v : Variation A 0 θ D) (hz : ∀ f ∈ R.history, θ (shift univ 0 f) = 0) :
    ∀ f ∈ R.history, Fixed A D f := by
  induction h with
  | nil =>
    rintro _ ⟨i,rfl⟩
    exact v.coord i
  | @snoc S R a b h g ih =>
    cases g with
    | @gate f P hf hi hs =>
      change ∀ f' ∈ insert f S.history, _ at hz ⊢
      have hs' := (h.sound (initial_sound q)).memory
      have he := ih (fun g hg => hz _ (Or.inr hg))
      have get {f : Scalar X} (hf : Available S.fast f) : Fixed A D f := by
        rcases hf with hf|⟨c,rfl⟩
        · exact he _ (hs' (Or.inl hf))
        · exact Fixed.const A D c
      intro g hg
      rcases hg with rfl|hg
      · rw [hu] at hf
        cases hf with
        | copy a => exact get a
        | add a b => exact (get a).add (get b)
        | sub a b => exact (get a).sub (get b)
        | mul a b => exact (get a).mul (get b)
        | div a b e => exact (get a).div (get b) e ⟨0,mem_univ _⟩
        | exp a =>
          apply v.exp_fixed (get a)
          rcases a with a|⟨c,rfl⟩
          · exact hz _ (Or.inr (hs' (Or.inl a)))
          · simp [shift]; exact map_zero θ
        | log a e =>
          exact v.log_fixed (get a) e (fun x hx => (analyticAt_log (e x hx)).comp
            ((get a).onDom x hx)) (hz _ (Or.inl rfl))
      · exact he _ hg
    | _ => exact ih hz

theorem history_span [NeZero n] {R : State (Inputs n d) (Fin n)}
    (h : Run (attention n d M) (initial _ _) R t) (hr : R.done = univ) (i p q : Fin n) :
    shift univ 0 (delta (d:=d) i p q) ∈ Submodule.span ℚ
      (range fun f : R.history => shift univ 0 f.val) := by
  obtain ⟨L,hL,hR,A,hA⟩ := MatrixComplexity.Functional.LogForms.real_prescribe (X:=Inputs n d) isOpen_univ isPreconnected_univ (mem_univ 0)
  apply rational_span
  intro θ ht
  obtain ⟨D,hD,he⟩ := hA θ
  have v : Variation A 0 θ D := ⟨isOpen_univ,mem_univ _,hD,he⟩
  have hs := h.sound (initial_sound _)
  obtain ⟨f,hf,hf'⟩ := hs.result i (by simp [hr])
  have hfixed := freeze h rfl v (fun f hf => ht ⟨_,hf⟩) f (hs.memory (Or.inr hf))
  unfold delta
  rw [shift_sub,map_sub,sub_eq_zero]
  exact score_same i v (hfixed.congr isOpen_univ (fun x hx => hf' x hx)) p q

open AnalyticTaylor

theorem span_two {f : Scalar X} {π : Frame X Y} {L : Layer Y}
    (hh : ∀ g ∈ S.history, Has π (linear Y) L ⊤ g)
    (hf : shift univ 0 f ∈ Submodule.span ℚ (range fun g : S.history => shift univ 0 g.val)) :
    component π 2 f ∈ L := by
  let accept (g : Scalar X) := (∀ z, AnalyticAt ℝ (cut π g z) 0) ∧ component π 2 g ∈ L
  have ha : accept (shift univ 0 f) := by
    generalize shift univ 0 f = p at *
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨i,rfl⟩ := hg
      have he : shift univ (0 : Data X) i.val = i.val - (fun _ => i.val 0) :=
        funext fun x => shift_apply (mem_univ _) _ _
      dsimp only
      rw [he]
      have h := (hh _ i.property).sub (has_const _ (i.val 0))
      exact ⟨h.analytic,h.two⟩
    | zero => exact ⟨fun _ => analyticAt_const,(has_const (A₁:=⊤) (A₃:=⊤) π 0).two⟩
    | add g h _ _ a b =>
      refine ⟨fun z => (a.1 z).fun_add (b.1 z),?_⟩
      apply Set.mem_of_eq_of_mem _ (L.add_mem a.2 b.2)
      exact funext fun z => term_add (a.1 z) (b.1 z) _
    | smul r g _ a =>
      rw [← Rat.cast_smul_eq_qsmul ℝ]
      refine ⟨fun z => analyticAt_const.fun_mul (a.1 z),?_⟩
      apply Set.mem_of_eq_of_mem _ (L.smul_mem (r:ℝ) a.2)
      funext z
      change term 2 (fun t => (r:ℝ) * cut π g z t) = (r:ℝ) * term 2 (cut π g z)
      rw [(convolve (f:=fun _ => (r:ℝ)) analyticAt_const (a.1 z)).2.1]
      simp [term, PowerSeries.coeff_C]
  have he : f = shift univ 0 f + (fun _ => f 0) := by
    funext x
    rw [Pi.add_apply,shift_apply (mem_univ _),sub_add_cancel]
  rw [he]
  apply Set.mem_of_eq_of_mem _ (L.add_mem ha.2 (has_const (A₁:=⊤) (A₃:=⊤) π (f 0)).two)
  exact funext fun z => term_add (ha.1 z) (g:=fun _ => f 0) analyticAt_const _

theorem extract {d : ℕ} (i j k : Fin n) :
    component (atPoint (0 : Data (Inputs n d))) 2 (delta i j k) = delta i j k := by
  let π := atPoint (0 : Data (Inputs n d))
  let f (p : Fin n) (x : Data (Inputs n d)) := score x i p
  have ha (p : Fin n) (z) : AnalyticAt ℝ (cut π (f p) z) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun e _ =>
      ((has_coord (A₂:=⊤) (A₃:=⊤) π (qPort i e)).analytic z).fun_mul
        ((has_coord (A₂:=⊤) (A₃:=⊤) π (kPort p e)).analytic z)
  have he (p) : component π 2 (f p) = f p := dot_layer π (qPort i) (kPort p)
  exact (show component π 2 (delta i j k) = component π 2 (f j) - component π 2 (f k) from
    funext fun z => term_sub (ha j z) (ha k z) _).trans (by rw [he,he];rfl)

theorem internal_cover (hm : 0 < M)
    (h : ComputesIO (attention (n+1) d M) T) :
    ∃ p, p*M ≤ T+M ∧ Cover (2*M) (2*M) ((2*M)*(2*M)) (bundle ℝ 1 (n+1) d n) p := by
  obtain ⟨S,t,hr,hd,ht⟩ := h
  obtain ⟨p,hp,H,L,D,hB,_,hg⟩ := hr.account (π:=atPoint 0) hm (mem_univ _)
  let f (k : Site 1 (n+1) n) := delta (d:=d) k.2.1 k.2.2.succ 0
  have hf (k : Site 1 (n+1) n) : f k ∈ L := by
    have h := span_two hg (history_span hr hd k.2.1 k.2.2.succ 0)
    rw [extract] at h
    exact h
  let a (i : Site 1 (n+1) d) := spike (qPort i.2.1 i.2.2)
  let b (j : Site 1 d n) := spike (kPort j.2.2.succ j.2.1)
  have he : recover a b f = bundle ℝ 1 (n+1) d n := by
    funext e
    rcases e with ⟨⟨g,i,j⟩,⟨h,j',k⟩,l,i',k'⟩
    obtain rfl := units g h
    obtain rfl := units g l
    simp only [recover,pairPart,f,delta,score,a,b,Pi.add_apply,spike,qPort,kPort,
      Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,↓reduceIte,Prod.mk.injEq,add_zero,zero_add,
      Fin.succ_ne_zero,Fin.succ_inj,false_and,mul_zero,zero_mul,Finset.sum_const_zero,
      sub_zero,bundle,eq_self,true_and]
    simp_rw [show ∀ r, (k=k' ∧ j'=r) = (j'=r ∧ k=k') from fun _ => propext and_comm]
    exact impulse
  refine ⟨p,hp.bound.trans (Nat.add_le_add_right ht _),?_⟩
  rw [← he]
  exact hB.internal a b hf

end MatrixComplexity.Communication
