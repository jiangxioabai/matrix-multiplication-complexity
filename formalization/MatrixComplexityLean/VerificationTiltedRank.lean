import MatrixComplexityLean.VerificationBorderLimit
import MatrixComplexityLean.VerificationReverseGradient
import MatrixComplexityLean.VerificationTiltDerivatives
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Recovering the mixed rank of a tilted selection

The mixed derivative of the gradient is restricted to the tangent directions
of the selected graph. The inverse of the output block applies only to the
third factor of the resulting tensor.
-/

namespace MatrixComplexity.MatrixProductVerification

open AnalyticRank BilinearAlgorithms Filter Set
open scoped ContDiff Topology

section Frechet

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem hasDerivAt_rankLine (base direction : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => base + s • direction) direction t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const direction).const_add base

private theorem tendsto_rankLine (base direction : E) :
    Tendsto (fun t : ℝ => base + t • direction) (𝓝 0) (𝓝 base) := by
  have h := (hasDerivAt_rankLine base direction 0).continuousAt
  change Tendsto (fun t : ℝ => base + t • direction) (𝓝 0) (𝓝 (base + 0 • direction)) at h
  simpa only [zero_smul, add_zero] using h

private theorem mixedSlice_eq_secondFDeriv_read
    {G : E → Z} {b x y : E} {D : E →L[ℝ] (E →L[ℝ] Z)}
    (read : Z →L[ℝ] ℝ)
    (hnear : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ G (b + t • y))
    (hsecond : HasFDerivAt (fderiv ℝ G) D b) :
    deriv (leftSlope fun s t => read (G (b + t • y + s • x))) 0 = read (D y x) := by
  have heq : leftSlope (fun s t => read (G (b + t • y + s • x))) =ᶠ[𝓝 0]
      fun t => read (fderiv ℝ G (b + t • y) x) := by
    filter_upwards [hnear] with t ht
    have hg : HasDerivAt (fun s : ℝ => G (b + t • y + s • x))
        (fderiv ℝ G (b + t • y) x) 0 :=
      ht.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_rankLine (b + t • y) x 0) (by simp)
    exact (HasFDerivAt.comp_hasDerivAt 0 read.hasFDerivAt hg).deriv
  have hd : HasDerivAt (fun t : ℝ => fderiv ℝ G (b + t • y)) (D y) 0 :=
    hsecond.comp_hasDerivAt_of_eq 0 (hasDerivAt_rankLine b y 0) (by simp)
  have hv : HasDerivAt (fun t : ℝ => fderiv ℝ G (b + t • y) x) (D y x) 0 := by
    simpa only [map_zero, add_zero] using hd.clm_apply (hasDerivAt_const (0 : ℝ) x)
  have hread := HasFDerivAt.comp_hasDerivAt 0 read.hasFDerivAt hv
  exact (hread.congr_of_eventuallyEq heq).deriv

end Frechet

variable {X I J L : Type*} [Fintype X] [DecidableEq X] [Fintype L]

/-- The coefficient rank of the gradient Hessian on any two families of
input directions is bounded by six times the path's nonlinear gate count. -/
theorem coefficientRankAtMost_gradient_hessian {n : ℕ} (P : Program X n)
    (tests : List (Fin n × Fin n)) (coordinates : L → X) (base : X → ℝ)
    (left : I → X → ℝ) (right : J → X → ℝ) (h : P.StandardRegularAt base) :
    let G := fun value k => P.equalityGradient tests value (coordinates k)
    CoefficientRankAtMost (fun e : I × (J × L) =>
      (fderiv ℝ (fderiv ℝ G) base) (right e.2.1) (left e.1) e.2.2)
      (6 * P.nonlinearCount) := by
  let G : (X → ℝ) → L → ℝ := fun value k => P.equalityGradient tests value (coordinates k)
  have hG : ContDiffAt ℝ ((1 : ℕ∞ω) + 1) G base :=
    P.contDiffAt_equalityGradient_outputs tests coordinates base h
  have hH := hG.fderiv_right_succ.differentiableAt_one.hasFDerivAt
  have hnear (j : J) : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ G (base + t • right j) := by
    filter_upwards [(tendsto_rankLine base (right j)).eventually
      (P.isOpen_standardRegularAt.mem_nhds h)] with t ht
    exact (P.contDiffAt_equalityGradient_outputs (order := 1) tests coordinates _ ht).differentiableAt_one
  have heq (e : I × (J × L)) :
      deriv (leftSlope fun s t => P.equalityGradient tests
        (fun x => base x + s * left e.1 x + t * right e.2.1 x) (coordinates e.2.2)) 0 =
      (fderiv ℝ (fderiv ℝ G) base) (right e.2.1) (left e.1) e.2.2 := by
    have hline : (fun s t : ℝ => (fun x => base x + s * left e.1 x + t * right e.2.1 x) :
        ℝ → ℝ → (X → ℝ)) = fun s t : ℝ => base + t • right e.2.1 + s • left e.1 := by
      funext s t x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_comm]
    have hs := mixedSlice_eq_secondFDeriv_read (x := left e.1)
      (ContinuousLinearMap.proj e.2.2) (hnear e.2.1) hH
    change deriv (leftSlope fun s t => (G ((fun s t : ℝ =>
      base + t • right e.2.1 + s • left e.1) s t)) e.2.2) 0 = _ at hs
    rw [← hline] at hs
    exact hs
  have hr := coefficientRankAtMost_equalityGradient_mixedDerivative P tests base
    (fun x i => left i x) (fun x j => right j x) coordinates h
  dsimp only
  rw [← funext heq]
  exact hr

/-- Inverting the output block in the mixed stationarity equation preserves
the bound on the number of products in a rank decomposition. -/
theorem coefficientRankAtMost_of_invertible_output_block
    {H M : I → J → L → ℝ} {r : ℕ}
    (hH : CoefficientRankAtMost (fun e : I × (J × L) => H e.1 e.2.1 e.2.2) r)
    (block : (L → ℝ) →ₗ[ℝ] (L → ℝ)) (hblock : Function.Bijective block)
    (hmixed : ∀ i j, block (M i j) = -H i j) :
    CoefficientRankAtMost (fun e : I × (J × L) => M e.1 e.2.1 e.2.2) r := by
  let equiv := LinearEquiv.ofBijective block hblock
  let recover : (L → ℝ) →ₗ[ℝ] (L → ℝ) := -equiv.symm.toLinearMap
  have hrecovered (i : I) (j : J) : recover (H i j) = M i j := by
    change -equiv.symm (H i j) = M i j
    rw [← map_neg, ← hmixed i j]
    exact equiv.symm_apply_apply (M i j)
  simpa only [hrecovered] using coefficientRankAtMost_outputLinear hH recover

/-- Equation (10) transfers the bound on the gradient Hessian to the mixed
directional derivatives of the selected graph. The path and derivative
witnesses are taken on a smooth positive-tilt patch. -/
theorem coefficientRankAtMost_tilted_mixed_of_stationary {n : ℕ} (P : Program X n)
    (tests : List (Fin n × Fin n)) (coordinates : L → X) (base : X → ℝ)
    (left : I → X → ℝ) (right : J → X → ℝ) (M : I → J → L → ℝ)
    (embed : (L → ℝ) →L[ℝ] (X → ℝ)) (h : P.StandardRegularAt base)
    (path : I → J → ℝ → ℝ → X → ℝ) (first : I → J → ℝ → X → ℝ)
    (hbase : ∀ i j, path i j 0 0 = base) (hleft₀ : ∀ i j, first i j 0 = left i)
    (hleft : ∀ i j, ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => path i j s t) (first i j t) 0)
    (hright : ∀ i j, HasDerivAt (path i j 0) (right j) 0)
    (hM : ∀ i j, HasDerivAt (first i j) (embed (M i j)) 0)
    (tilt : L → ℝ)
    (hstationary : ∀ i j, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ),
      (fun k => P.equalityGradient tests (path i j s t) (coordinates k)) = tilt)
    (hblock : Function.Bijective ((fderiv ℝ
      (fun value k => P.equalityGradient tests value (coordinates k)) base).comp embed)) :
    CoefficientRankAtMost (fun e : I × (J × L) => M e.1 e.2.1 e.2.2) (6 * P.nonlinearCount) := by
  let G : (X → ℝ) → L → ℝ := fun value k => P.equalityGradient tests value (coordinates k)
  let DG := fderiv ℝ G
  let H := fderiv ℝ DG base
  have hG : ContDiffAt ℝ ((1 : ℕ∞ω) + 1) G base :=
    P.contDiffAt_equalityGradient_outputs tests coordinates base h
  have hH : HasFDerivAt DG H base := hG.fderiv_right_succ.differentiableAt_one.hasFDerivAt
  have hrank := coefficientRankAtMost_gradient_hessian P tests coordinates base left right h
  let block := ((DG base).comp embed).toLinearMap
  refine coefficientRankAtMost_of_invertible_output_block
    (H := fun i j => H (right j) (left i)) hrank block hblock ?_
  intro i j
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), HasFDerivAt G (DG (path i j 0 t)) (path i j 0 t) := by
    have hp : Tendsto (path i j 0) (𝓝 0) (𝓝 base) := by
      have hp' : Tendsto (path i j 0) (𝓝 0) (𝓝 (path i j 0 0)) :=
        (hright i j).continuousAt
      rwa [hbase i j] at hp'
    filter_upwards [hp.eventually (P.isOpen_standardRegularAt.mem_nhds h)] with t ht
    exact ContDiffAt.differentiableAt_one
      (P.contDiffAt_equalityGradient_outputs (order := 1) tests coordinates _ ht) |>.hasFDerivAt
  have hsecond : HasFDerivAt DG H (path i j 0 0) := by simpa only [hbase i j] using hH
  have heq := gradientDerivative_mixed_eq_neg G DG (path i j) (first i j) tilt
    (hleft i j) (hright i j) (hM i j) hnear hsecond (hstationary i j)
  change DG base (embed (M i j)) = -(H (right j) (left i))
  simpa only [hbase i j, hleft₀ i j] using heq

/-- Smooth dependence of the stationary output on the entire tilt vector
makes the output block in (10) invertible for every nonzero tilt scale. -/
theorem outputBlock_bijective_of_tilt_family
    {E C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    (G : E → C) (embed : C →L[ℝ] E) (fixed : E) (selection : C → C) (v : C)
    {D : E →L[ℝ] C} {Ds : C →L[ℝ] C}
    (hG : HasFDerivAt G D (fixed + embed (selection v)))
    (hs : HasFDerivAt selection Ds v) {t : ℝ} (ht : t ≠ 0)
    (hstationary : ∀ᶠ w in 𝓝 v, G (fixed + embed (selection w)) = t • w) :
    Function.Bijective (D.comp embed) := by
  have hp : HasFDerivAt (fun z => fixed + embed z) embed (selection v) :=
    embed.hasFDerivAt.const_add fixed
  exact gradientDerivative_bijective_of_stationary_selection (hG.comp (selection v) hp) hs ht
    hstationary

/-- On a smooth stationary patch with invertible output block, the actual
Hessian of the selected output has coefficient rank at most `6*m` in two
families of input directions. The two families may come from distinct
coordinate blocks of the original inputs. -/
theorem coefficientRankAtMost_smooth_selection_hessian
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {n : ℕ} (P : Program X n) (tests : List (Fin n × Fin n)) (coordinates : L → X)
    (inputs : B →L[ℝ] (X → ℝ)) (embed : (L → ℝ) →L[ℝ] (X → ℝ))
    (selection : B → L → ℝ) (u : B) (left : I → B) (right : J → B) (tilt : L → ℝ)
    (hlocal : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ((1 : ℕ∞ω) + 1) selection w)
    (h : P.StandardRegularAt (inputs u + embed (selection u)))
    (hstationary : ∀ᶠ w in 𝓝 u,
      (fun k => P.equalityGradient tests (inputs w + embed (selection w)) (coordinates k)) = tilt)
    (hblock : Function.Bijective ((fderiv ℝ
      (fun value k => P.equalityGradient tests value (coordinates k))
      (inputs u + embed (selection u))).comp embed)) :
    CoefficientRankAtMost (fun e : I × (J × L) =>
      (fderiv ℝ (fderiv ℝ selection) u) (right e.2.1) (left e.1) e.2.2)
      (6 * P.nonlinearCount) := by
  let graph (w : B) := inputs w + embed (selection w)
  let tangent (w d : B) := inputs d + embed (fderiv ℝ selection w d)
  let path (i : I) (j : J) (s t : ℝ) := graph (u + t • right j + s • left i)
  let first (i : I) (j : J) (t : ℝ) := tangent (u + t • right j) (left i)
  let H := fderiv ℝ (fderiv ℝ selection) u
  have hgraph (w : B) (hw : DifferentiableAt ℝ selection w) :
      HasFDerivAt graph (inputs + embed.comp (fderiv ℝ selection w)) w :=
    inputs.hasFDerivAt.add (embed.hasFDerivAt.comp w hw.hasFDerivAt)
  refine coefficientRankAtMost_tilted_mixed_of_stationary P tests coordinates (graph u)
    (fun i => tangent u (left i)) (fun j => tangent u (right j)) (fun i j => H (right j) (left i))
    embed h path first (fun i j => by simp [path]) (fun i j => by simp [first])
    ?_ ?_ ?_ tilt ?_ hblock
  · intro i j
    filter_upwards [(tendsto_rankLine u (right j)).eventually hlocal] with t ht
    have hg := hgraph (u + t • right j) (ht.differentiableAt (by simp))
    have hc := hg.comp_hasDerivAt_of_eq 0 (hasDerivAt_rankLine (u + t • right j) (left i) 0)
      (by simp)
    convert! hc using 1 <;> simp [path, first, tangent, Function.comp_apply]
  · intro i j
    have hg := hgraph u (hlocal.self_of_nhds.differentiableAt (by simp))
    have hc := hg.comp_hasDerivAt_of_eq 0 (hasDerivAt_rankLine u (right j) 0) (by simp)
    convert! hc using 1 <;> simp [path, Function.comp_def]
  · intro i j
    have hH : HasFDerivAt (fderiv ℝ selection) H u :=
      hlocal.self_of_nhds.fderiv_right_succ.differentiableAt_one.hasFDerivAt
    have hc := hH.comp_hasDerivAt_of_eq 0 (hasDerivAt_rankLine u (right j) 0) (by simp)
    have hv : HasDerivAt (fun t : ℝ => fderiv ℝ selection (u + t • right j) (left i))
        (H (right j) (left i)) 0 := by
      convert! hc.clm_apply (hasDerivAt_const (0 : ℝ) (left i)) using 1 <;>
        simp only [Function.comp_apply, map_zero, add_zero]
    have hout := HasFDerivAt.comp_hasDerivAt 0 embed.hasFDerivAt hv
    convert! hout.const_add (inputs (left i)) using 1 <;>
      simp [first, tangent, Function.comp_apply]
  · intro i j
    filter_upwards [(tendsto_rankLine u (right j)).eventually hstationary.eventually_nhds] with t ht
    exact (tendsto_rankLine (u + t • right j) (left i)).eventually ht

private theorem update_eq_add_single {D : Type*} [DecidableEq D]
    (u : D → ℝ) (i : D) (s : ℝ) :
    Function.update u i (u i + s) = u + s • Pi.single i 1 := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [Pi.smul_apply, smul_eq_mul]
  · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj, Pi.smul_apply, smul_eq_mul]

private theorem mixedError_eq_shifted_slice [DecidableEq I] [DecidableEq J]
    {V T : Type*} (F : (I → ℝ) → (J → ℝ) → V → T → L → ℝ)
    (x : I → ℝ) (y : J → ℝ) (v : V) (t : T) (i : I) (j : J) (k : L) :
    mixedError F x y v t (i, j, k) = deriv (leftSlope fun s q =>
      coordinateSlice F (i, j, k) x y v t (x i + s) (y j + q)) 0 := by
  let slice := coordinateSlice F (i, j, k) x y v t
  have hleft (b : ℝ) :
      deriv (fun s => slice (x i + s) b) 0 = deriv (fun a => slice a b) (x i) := by
    simpa only [add_zero] using deriv_comp_const_add (fun a : ℝ => slice a b) (x i) 0
  change deriv (fun b => deriv (fun a => slice a b) (x i)) (y j) =
    deriv (fun q => deriv (fun s => slice (x i + s) (y j + q)) 0) 0
  simp_rw [hleft]
  simpa only [add_zero] using
    (deriv_comp_const_add (fun b : ℝ => deriv (fun a => slice a b) (x i)) (y j) 0).symm

/-- The ordinary mixed derivative in two coordinate slots is the relevant
entry of the Fréchet Hessian. This aligns the local rank statement with the
closed-rectangle limit proof. -/
theorem mixedError_eq_coordinate_hessian [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] {V T : Type*} (F : (I → ℝ) → (J → ℝ) → V → T → L → ℝ)
    (x : I → ℝ) (y : J → ℝ) (v : V) (t : T) (i : I) (j : J) (k : L)
    (h : ∀ᶠ u : (I → ℝ) × (J → ℝ) in 𝓝 (x, y),
      ContDiffAt ℝ ((1 : ℕ∞ω) + 1) (fun w : (I → ℝ) × (J → ℝ) => F w.1 w.2 v t) u) :
    let G := fun w : (I → ℝ) × (J → ℝ) => F w.1 w.2 v t
    mixedError F x y v t (i, j, k) =
      (fderiv ℝ (fderiv ℝ G) (x, y)) (0, Pi.single j 1) (Pi.single i 1, 0) k := by
  let G := fun w : (I → ℝ) × (J → ℝ) => F w.1 w.2 v t
  let slice := coordinateSlice F (i, j, k) x y v t
  have hs : mixedError F x y v t (i, j, k) =
      deriv (leftSlope fun s q => slice (x i + s) (y j + q)) 0 :=
    mixedError_eq_shifted_slice F x y v t i j k
  let left : (I → ℝ) × (J → ℝ) := (Pi.single i 1, 0)
  let right : (I → ℝ) × (J → ℝ) := (0, Pi.single j 1)
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ G ((x, y) + s • right) := by
    filter_upwards [(tendsto_rankLine (x, y) right).eventually h] with s hs
    exact hs.differentiableAt (by simp)
  have hH : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (x, y)) (x, y) :=
    h.self_of_nhds.fderiv_right_succ.differentiableAt_one.hasFDerivAt
  have hslice : (fun s q => slice (x i + s) (y j + q)) =
      fun s q => (G ((x, y) + q • right + s • left)) k := by
    funext s q
    simp [slice, coordinateSlice, G, left, right, update_eq_add_single]
  rw [hs, hslice]
  exact mixedSlice_eq_secondFDeriv_read (ContinuousLinearMap.proj k) hnear hH

/-- With additional parameters in the base space, both coordinate
directions have zero components in those parameters. -/
theorem mixedError_eq_parameter_hessian [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] {V T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : (I → ℝ) → (J → ℝ) → V → T → L → ℝ) (t : T)
    (p : (I → ℝ) × ((J → ℝ) × V)) (e : I × (J × L))
    (h : ∀ᶠ q : (I → ℝ) × ((J → ℝ) × V) in 𝓝 p,
      ContDiffAt ℝ ((1 : ℕ∞ω) + 1)
        (fun w : (I → ℝ) × ((J → ℝ) × V) => F w.1 w.2.1 w.2.2 t) q) :
    let G := fun w : (I → ℝ) × ((J → ℝ) × V) => F w.1 w.2.1 w.2.2 t
    mixedError F p.1 p.2.1 p.2.2 t e =
      (fderiv ℝ (fderiv ℝ G) p) (0, Pi.single e.2.1 1, 0) (Pi.single e.1 1, 0, 0) e.2.2 := by
  rcases e with ⟨i, j, k⟩
  let G := fun w : (I → ℝ) × ((J → ℝ) × V) => F w.1 w.2.1 w.2.2 t
  let left : (I → ℝ) × ((J → ℝ) × V) := (Pi.single i 1, 0, 0)
  let right : (I → ℝ) × ((J → ℝ) × V) := (0, Pi.single j 1, 0)
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ G (p + s • right) := by
    filter_upwards [(tendsto_rankLine p right).eventually h] with s hs
    exact hs.differentiableAt (by simp)
  have hH : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) p) p :=
    h.self_of_nhds.fderiv_right_succ.differentiableAt_one.hasFDerivAt
  have hslice : (fun s q => coordinateSlice F (i, j, k) p.1 p.2.1 p.2.2 t
      (p.1 i + s) (p.2.1 j + q)) =
      fun s q => (G (p + q • right + s • left)) k := by
    funext s q
    simp [coordinateSlice, G, left, right, update_eq_add_single]
  rw [mixedError_eq_shifted_slice, hslice]
  exact mixedSlice_eq_secondFDeriv_read (ContinuousLinearMap.proj k) hnear hH

/-- Joint `C²` regularity makes each mixed coefficient continuous
in the base variables when the tilt direction also varies. -/
theorem continuousOn_mixedError_of_contDiffAt_two [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] {V T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : (I → ℝ) → (J → ℝ) → V → T → L → ℝ) (t : T) (e : I × (J × L))
    {U : Set ((I → ℝ) × ((J → ℝ) × V))} (hU : IsOpen U)
    (h : ∀ q ∈ U, ContDiffAt ℝ ((1 : ℕ∞ω) + 1)
      (fun w : (I → ℝ) × ((J → ℝ) × V) => F w.1 w.2.1 w.2.2 t) q) :
    ContinuousOn (fun p => mixedError F p.1 p.2.1 p.2.2 t e) U := by
  let G := fun w : (I → ℝ) × ((J → ℝ) × V) => F w.1 w.2.1 w.2.2 t
  let l : (I → ℝ) × ((J → ℝ) × V) := (Pi.single e.1 1, 0, 0)
  let r : (I → ℝ) × ((J → ℝ) × V) := (0, Pi.single e.2.1 1, 0)
  have hc : ContinuousOn (fun p => fderiv ℝ (fderiv ℝ G) p r l e.2.2) U := by
    intro p hp
    have hG : ContDiffAt ℝ ((0 : ℕ∞ω) + 1 + 1) G p := h p hp
    have hH := hG.fderiv_right_succ.fderiv_right_succ.continuousAt
    have hd := (hH.clm_apply (g := fun _ => r) continuousAt_const).clm_apply
      (g := fun _ => l) continuousAt_const
    exact ((continuous_apply e.2.2).continuousAt.comp hd).continuousWithinAt
  apply hc.congr
  intro p hp
  have hnear : ∀ᶠ q in 𝓝 p, q ∈ U := hU.mem_nhds hp
  exact mixedError_eq_parameter_hessian F t p e (hnear.mono h)

end MatrixComplexity.MatrixProductVerification
