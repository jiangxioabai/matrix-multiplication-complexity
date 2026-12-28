import MatrixComplexityLean.PreprocessedGateLift

/-! # Mixed rank of a selected family of score projections -/

noncomputable section

namespace MatrixComplexity.PreprocessedAttention

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler
  BilinearAlgorithms Filter Set
open scoped Topology

variable {X Y I J O C : Type} [Fintype X] [Fintype Y] [Fintype C] {n s : ℕ}

abbrev ScoreMap (X Y O : Type) := (Y → ℝ) → (X → ℝ) → O → ℝ

def mixedScore (p : ScoreMap X Y O) (x : X → ℝ) (y : Y → ℝ)
    (l : I → X → ℝ) (r : J → Y → ℝ) (e : I × J × O) :=
  deriv (leftSlope fun a b => p (y + b • r e.2.1) (x + a • l e.1) e.2.2) 0

def Projects (p : ScoreMap X Y O) (x : X → ℝ) (U : Set (X → ℝ))
    (P : Source (X ⊕ C) n) (B : O → Fin n → ℚ) (y : Y → ℝ) (c : C → ℝ) : Prop :=
  P.toProgram.StandardRegularAt (Sum.elim x c) ∧
    ∀ q ∈ U, ∀ o, p y q o - p y x o = ∑ i, (B o i:ℝ) *
      (P.toProgram.eval (Sum.elim q c) i - P.toProgram.eval (Sum.elim x c) i)

theorem projected_family_rank {p : ScoreMap X Y O} {x : X → ℝ} {y : Y → ℝ}
    {U : Set (X → ℝ)} {V : Set (Y → ℝ)} (hx : U ∈ 𝓝 x) (hy : V ∈ 𝓝 y)
    (P : Source (X ⊕ C) n) (B : O → Fin n → ℚ) (g : (Y → ℝ) → C → ℝ)
    (hg : DifferentiableAt ℝ g y) (hp : ∀ z ∈ V, Projects p x U P B z (g z))
    (l : I → X → ℝ) (r : J → Y → ℝ) :
    CoefficientRankAtMost (mixedScore p x y l r) (2 * P.toProgram.arithmeticCount) := by
  let path (j : J) (t : ℝ) := y + t • r j
  let slots (j : J) (t : ℝ) := g (path j t)
  let dc (j : J) (a : C) := fderiv ℝ (fun z => g z a) y (r j)
  let curve (i : I) (j : J) (u v : ℝ) := Sum.elim (x + u • l i) (slots j v)
  let L (a : X ⊕ C) (i : I) := Sum.elim (l i) 0 a
  let R (a : X ⊕ C) (j : J) := Sum.elim (0 : X → ℝ) (dc j) a
  let w (o : O) (i : Fin n) := (B o i:ℝ)
  have hd (j : J) (a : C) : HasDerivAt (fun t => slots j t a) (dc j a) 0 := by
    have h : HasDerivAt (path j) (r j) 0 := by
      simpa only [path,one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const (r j)).const_add y)
    have hg' : DifferentiableAt ℝ (fun z => g z a) y := differentiableAt_pi.mp hg a
    exact hg'.hasFDerivAt.comp_hasDerivAt_of_eq (x:=(0:ℝ)) h (by simp [path])
  have hr := (hp y (mem_of_mem_nhds hy)).1
  have hjet := projected_derivative_rank P.toProgram (Sum.elim x (g y)) L R id w curve hr
    (fun i j a => query_cache_sliceJet x (l i) (g y) (dc j) (slots j)
      (fun a => by simp [slots,path]) (hd j) a)
  have heq (e : I × J × O) :
      deriv (leftSlope (fun u v => ∑ i, w e.2.2 i *
        P.toProgram.eval (curve e.1 e.2.1 u v) (id i))) 0 = mixedScore p x y l r e := by
    unfold mixedScore
    apply Filter.EventuallyEq.deriv_eq
    have hyd : Tendsto (path e.2.1) (𝓝 0) (𝓝 y) := by
      simpa [path] using! ((continuous_const.add (continuous_id.smul continuous_const) :
        Continuous (fun t : ℝ => y + t • r e.2.1)).continuousAt (x:=0)).tendsto
    filter_upwards [hyd.eventually hy] with v hv
    have hxd : Tendsto (fun u : ℝ => x + u • l e.1) (𝓝 0) (𝓝 x) := by
      simpa using! ((continuous_const.add (continuous_id.smul continuous_const) :
        Continuous (fun u : ℝ => x + u • l e.1)).continuousAt (x:=0)).tendsto
    let z := path e.2.1 v
    let c := slots e.2.1 v
    let constant := (∑ i, w e.2.2 i * P.toProgram.eval (Sum.elim x c) i) - p z x e.2.2
    have he : (fun u => ∑ i, w e.2.2 i * P.toProgram.eval (curve e.1 e.2.1 u v) (id i))
        =ᶠ[𝓝 (0:ℝ)] (fun u => p z (x + u • l e.1) e.2.2 + constant) := by
      filter_upwards [hxd.eventually hx] with u hu
      have h := (hp z hv).2 _ hu e.2.2
      simp only [mul_sub,Finset.sum_sub_distrib] at h
      dsimp only [constant,c,w,curve,id,slots,z] at h ⊢
      linarith
    exact he.deriv_eq.trans (deriv_add_const _)
  apply source_nonlinearRank_to_arithmeticRank
  rwa [funext heq] at hjet

end MatrixComplexity.PreprocessedAttention
