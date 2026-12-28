import MatrixComplexityLean.VerificationTameSigns
import MatrixComplexityLean.VerificationUniformTiltedMinimum
import MatrixComplexityLean.VerificationTiltedStripRank

/-!
# The frozen path has small real coefficient border rank

A smaller box in the claim variables has a first-order definition. The
tilted minimizer there agrees with a globally definable map. We use
smoothness only on a positive strip, and convergence only pointwise on
its base.
-/

noncomputable section
namespace MatrixComplexity.MatrixProductVerification
open FirstOrder Set Filter AnalyticRank BilinearAlgorithms ArithmeticPath
open scoped Topology ContDiff

variable {L : Language} [L.Structure ℝ] {I J E : Type} [Fintype I] [Fintype J] [Fintype E]

def joinInputs : ((I → ℝ) × (J → ℝ)) →L[ℝ] ((I ⊕ J) → ℝ) :=
  ContinuousLinearMap.pi fun
    | .inl i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
    | .inr j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _)

theorem joinInputs_apply (x : I → ℝ) (y : J → ℝ) :
    joinInputs (x,y) = Sum.elim x y := by
  funext i
  cases i <;> rfl

def joinedValue (T : I × (J × E) → ℝ) (u : (I ⊕ J) → ℝ) : E → ℝ :=
  bilinearValue T (u ∘ Sum.inl) (u ∘ Sum.inr)

theorem joinedValue_continuous (T : I × (J × E) → ℝ) : Continuous (joinedValue T) := by
  unfold joinedValue bilinearValue
  refine continuous_pi (fun k => continuous_finsetSum _ (fun i _ =>
    continuous_finsetSum _ (fun j _ => ?_)))
  exact (continuous_const.mul (continuous_apply (Sum.inl i : I ⊕ J))).mul (continuous_apply (Sum.inr j : I ⊕ J))

theorem ExpField.shrink_box {A : Type} [TopologicalSpace A]
    (F : ExpField L) (target : A → E → ℝ) (ht : Continuous target)
    {Ω : Set A} {K : Set (E → ℝ)} (ho : IsOpen Ω) (hn : Ω.Nonempty)
    (h : ∀ x ∈ Ω, target x ∈ interior K) :
    ∃ (U : Set A) (B : Set (E → ℝ)),
      IsOpen U ∧ U.Nonempty ∧ U ⊆ Ω ∧ IsCompact B ∧ B ⊆ K ∧
      Definable univ L B ∧ ∀ x ∈ U, target x ∈ interior B := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (h a ha))
  have hr' : 0 < r / 2 := half_pos hr
  exact ⟨Ω ∩ target ⁻¹' Metric.ball (target a) (r/2),Metric.closedBall (target a) (r/2),
    ho.inter (Metric.isOpen_ball.preimage ht),⟨a,ha,Metric.mem_ball_self hr'⟩,
    inter_subset_left, isCompact_closedBall _ _,
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hb, F.closedBox _ _ hr'.le,
    fun _ hx => interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball hx.2⟩

variable {l : ℕ}

theorem ExpField.definable_selector (F : ExpField L)
    (P : ArithmeticPath ((I ⊕ J) ⊕ Fin l))
    {K : Set (Fin l → ℝ)} (hK : Definable univ L K)
    {p : ((I ⊕ J) ⊕ Fin l) → ℝ} (hreg : P.program.StandardRegularAt p) :
    ∃ g : (BlockVars I J (Fin l) → ℝ) → Fin l → ℝ, DefinableMap L univ g ∧
      ∀ x v t y, y ∈ K → IsMinOn (P.tiltedObjective x v t) K y →
        (∀ z ∈ K, P.tiltedObjective x v t z = P.tiltedObjective x v t y → toLex y ≤ toLex z) →
        g (Sum.elim x (Sum.elim v (fun _ => t))) = y := by
  let Q := BlockVars I J (Fin l) ⊕ Fin l
  let u (q : Q → ℝ) (a : I ⊕ J) := q (.inl (.inl a))
  let v (q : Q → ℝ) (k : Fin l) := q (.inl (.inr (.inl k)))
  let t (q : Q → ℝ) := q (.inl (.inr (.inr ())))
  let z (q : Q → ℝ) (k : Fin l) := q (.inr k)
  let f (q : Q → ℝ) := P.tiltedObjective (u q) (v q) (t q) (z q)
  let input (q : Q → ℝ) := inputWithClaim (u q,z q)
  have hi : DefinableMap L univ input := by
    rintro (a|k)
    · simp only [input,inputWithClaim,Pi.add_apply,inputEmbed_inl,claimEmbed_inl,add_zero,u]
      exact DefinableFun.proj L
    · simp only [input,inputWithClaim,Pi.add_apply,inputEmbed_inr,claimEmbed_inr,zero_add,z]
      exact DefinableFun.proj L
  have hval := P.program.definable_eval_with_exp F.ops F.exp input hi
    (P.program.usesPrimitives_univ_of_standardRegularAt _ hreg)
  have hf : DefinableFun L univ f :=
    definable_tiltedPotential F.ops (mem_univ _) P.program P.equalities input hval
      t (DefinableFun.proj L) v z (fun _ => DefinableFun.proj L) (fun _ => DefinableFun.proj L)
  obtain ⟨g,hg,hs⟩ := F.lex_select hK hf
  exact ⟨g,hg,fun _ _ _ _ hy hm ht => hs _ _ hy hm ht⟩

/-- Apply the strip argument to a single compactly frozen accepting path. -/
theorem ArithmeticPath.border_of_frozen [DecidableEq I] [DecidableEq J]
    (F : ExpField L) (o : OMinimal L) (cell : CylindricalC2 L)
    (P : ArithmeticPath ((I ⊕ J) ⊕ Fin l)) (T : I × (J × Fin l) → ℝ)
    {Ω : Set ((I ⊕ J) → ℝ)} {K : Set (Fin l → ℝ)}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hregion : Ω ×ˢ K ⊆ P.region inputWithClaim)
    (hinside : ∀ x ∈ Ω, joinedValue T x ∈ interior K)
    (hzero : ∀ x ∈ Ω, ∀ z ∈ K,
      P.program.equalityPotential P.equalities (inputWithClaim (x,z)) = 0 ↔ z = joinedValue T x) :
    T ∈ closure {M | CoefficientRankAtMost M (6 * P.program.nonlinearCount)} := by
  have ht := joinedValue_continuous T
  obtain ⟨U,B,hu,hn,huΩ,hB,hBK,hd,hinside'⟩ :=
    F.shrink_box _ ht hΩ hne hinside
  have hreg : U ×ˢ B ⊆ P.region inputWithClaim :=
    fun _ h => hregion ⟨huΩ h.1,hBK h.2⟩
  obtain ⟨a,ha⟩ := hn
  have hp := (hreg (show (a,joinedValue T a) ∈ U ×ˢ B from
    ⟨ha,interior_subset (hinside' a ha)⟩)).1
  obtain ⟨g,hg,hlex⟩ := F.definable_selector P hd hp
  obtain ⟨x₀,r,τ,sel,hr,hτ,hball,hopt,hstat,hlim⟩ :=
    P.exists_uniform_stationary_lex_minimizer _ ht hu ⟨a,ha⟩ hB hreg hinside'
      (fun x hx z hz => hzero _ (huΩ hx) _ (hBK hz))
  let selected (x : I → ℝ) (y : J → ℝ) (v : Fin l → ℝ) (t : ℝ) := g (pack (x,y,v) t)
  have heq (x : I → ℝ) (y : J → ℝ) (hxy : joinInputs (x,y) ∈ Metric.ball x₀ r) (v t) :
      selected x y v t = sel (joinInputs (x,y)) v t := by
    obtain ⟨hz,hm,hl⟩ := hopt _ (hball (Metric.ball_subset_closedBall hxy)) v t
    have h := hlex _ _ _ _ hz hm hl
    rw [joinInputs_apply] at h ⊢
    exact h
  let toBase (w : BlockSpace I J (Fin l)) := joinInputs (w.1,w.2.1)
  let R := toBase ⁻¹' Metric.ball x₀ r ∩
    (fun w : BlockSpace I J (Fin l) => w.2.2) ⁻¹' Metric.ball 0 1
  have hopen : IsOpen R :=
    (Metric.isOpen_ball.preimage (joinInputs.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).inter
      (Metric.isOpen_ball.preimage (continuous_snd.comp continuous_snd))
  have hrne : R.Nonempty := by
    let p : BlockSpace I J (Fin l) := (x₀ ∘ Sum.inl,x₀ ∘ Sum.inr,0)
    have h : toBase p = x₀ := by
      funext i
      cases i <;> rfl
    refine ⟨p,?_,Metric.mem_ball_self zero_lt_one⟩
    exact show toBase p ∈ Metric.ball x₀ r from h.symm ▸ Metric.mem_ball_self hr
  obtain ⟨X,Y,W,hX,hY,hW,hn',hsub,hsm⟩ := cell.smooth_strip hg hopen hrne hτ
  refine mem_rankClosure_of_regular_tilted_minimizer_strip P.program P.equalities B
    joinInputs selected T X Y W hX hY hW hn' ?_ hsm ?_ ?_
  · intro x hx y hy v hv k
    obtain ⟨hb,hv'⟩ := hsub (show (x,y,v) ∈ X ×ˢ (Y ×ˢ W) from ⟨hx,hy,hv⟩)
    have h : Tendsto (selected x y v) (𝓝[>] (0 : ℝ)) (𝓝 (joinedValue T (joinInputs (x,y)))) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      obtain ⟨δ,hδ,hs⟩ := hlim ε hε
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht'
      rw [heq x y hb]
      exact hs _ hb _ hv' t ht'.1 ht'.2
    exact tendsto_pi_nhds.mp h k
  · filter_upwards [Ioo_mem_nhdsGT hτ] with t ht'
    intro x hx y hy v hv
    obtain ⟨hb,hv'⟩ := hsub (show (x,y,v) ∈ X ×ˢ (Y ×ˢ W) from ⟨hx,hy,hv⟩)
    rw [heq x y hb]
    exact (hstat _ hb _ hv' t ht'.1 ht'.2).1
  · intro _ p e s ε
    exact F.stable_gap o hg T p.val.1 p.val.2.1 p.val.2.2 e s ε

end MatrixComplexity.MatrixProductVerification
