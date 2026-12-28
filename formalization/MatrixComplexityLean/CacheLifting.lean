import MatrixComplexityLean.RegularCells
import MatrixComplexityLean.CacheGenericLift
import MatrixComplexityLean.RegularCells
import MatrixComplexityLean.CacheForwardRank
import MatrixComplexityLean.WeightedProductRanks
import MatrixComplexityLean.PreprocessedGateLift

/-! # Lifting a Zariski dense family through arbitrary preprocessing -/

noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates
open FirstOrder MatrixProductVerification AnalyticRank ReverseCompiler
  CircuitTopology CircuitWork PreprocessedAttention BilinearAlgorithms Tame Set MeasureTheory Filter
open scoped Topology

abbrev Ix (m p : ℕ) := Fin m × Fin p

variable {X C : Type} [Fintype X] [Fintype C] {n m p s : ℕ}
  {L : Language.{0,0}} [L.Structure ℝ]

def mm (M : Vec (Ix n m)) (B : Vec (Ix m p)) (o : Ix n p) :=
  ∑ k, M (o.1,k) * B (k,o.2)

def coeff (M : Vec (Ix n m)) (j : Ix m p) (o : Ix n p) :=
  if j.2 = o.2 then M (o.1,j.1) else 0

def basisEntry {Y : Type} [DecidableEq Y] (i : Y) : Vec Y := fun k => if i = k then 1 else 0

private theorem mm_deriv (M : Vec (Ix n m)) (B : Vec (Ix m p)) (j : Ix m p) (o : Ix n p) :
    HasDerivAt (fun t : ℝ => mm M (B + t • basisEntry j) o) (coeff M j o) 0 := by
  have he : (fun t : ℝ => mm M (B + t • basisEntry j) o) =
      (fun t : ℝ => mm M B o + t * coeff M j o) := by
    funext t
    simp only [mm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j.1]
    · simp [basisEntry,coeff,Prod.ext_iff]
      split <;> ring
    · intro k _ hk
      simp [basisEntry,Prod.ext_iff, Ne.symm hk]
    · simp
  rw [he]
  simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const (coeff M j o)).const_add (mm M B o))

def OnlineFamily (A : Vec X → Vec (Ix n m)) (P : Source (X ⊕ C) s)
    (out : Ix n p → Fin s) (B : Vec (Ix m p)) (c : Vec C) : Prop :=
  ∀ x, P.toProgram.StandardRegularAt (Sum.elim x c) ∧
    ∀ o, P.toProgram.eval (Sum.elim x c) (out o) = mm (A x) B o

def DefFamily (L : Language.{0,0}) [L.Structure ℝ] (A : Vec X → Vec (Ix n m)) : Prop :=
  ∀ {Z : Type} (x : Vec Z → Vec X), DefinableMap L univ x →
    ∀ i, DefinableFun L univ (fun u => A (x u) i)

theorem online_form (F : ExpField L) {A : Vec X → Vec (Ix n m)} (hA : DefFamily L A)
    (P : Source (X ⊕ C) s) (out : Ix n p → Fin s) :
    Form L (fun v : Vec (Ix m p ⊕ C) => OnlineFamily A P out (v ∘ Sum.inl) (v ∘ Sum.inr)) := by
  apply Form.forallVec
  let Z := (Ix m p ⊕ C) ⊕ X
  let x (z : Vec Z) := fun i => z (.inr i)
  let c (z : Vec Z) := fun i => z (.inl (.inr i))
  have hx : DefinableMap L univ x := fun _ => DefinableFun.proj L
  have hu : DefinableMap L univ (fun z => Sum.elim (x z) (c z)) := by
    rintro (i|i) <;> exact DefinableFun.proj L
  apply Form.and (source_regular F P hu)
  apply Form.all
  intro o
  apply Form.eq (source_def F P hu _)
  apply F.finsum
  intro k
  exact definable_binary_comp F.ops.mul (hA x hx (o.1,k)) (DefinableFun.proj L)

theorem first_variation {A : Vec X → Vec (Ix n m)} (P : Source (X ⊕ C) s)
    (out : Ix n p → Fin s) {V : Set (Vec (Ix m p))} {B : Vec (Ix m p)}
    (g : Vec (Ix m p) → Vec C) (hB : V ∈ 𝓝 B) (hg : DifferentiableAt ℝ g B)
    (h : ∀ D ∈ V, OnlineFamily A P out D (g D)) :
    ∃ r : X ⊕ C → Vec (Ix m p), ∀ x, ∃ z, ∀ j o,
      forward r P.toProgram z (out o) j = coeff (A x) j o := by
  let path (j : Ix m p) (t : ℝ) := B + t • basisEntry j
  let dc (j : Ix m p) (a : C) := fderiv ℝ (fun z => g z a) B (basisEntry j)
  let r (a : X ⊕ C) (j : Ix m p) := Sum.elim (0 : Vec X) (dc j) a
  refine ⟨r,fun x => ?_⟩
  let base := Sum.elim x (g B)
  obtain ⟨z,hz⟩ := forward_specializes r P.toProgram base
  refine ⟨z,fun j o => ?_⟩
  have hp : HasDerivAt (path j) (basisEntry j) 0 := by
    simpa only [path,one_smul] using!
      (((hasDerivAt_id' (0:ℝ)).smul_const (basisEntry j)).const_add B)
  have hd (a : C) : HasDerivAt (fun t => g (path j t) a) (dc j a) 0 :=
    (differentiableAt_pi.mp hg a).hasFDerivAt.comp_hasDerivAt_of_eq (x:=(0:ℝ)) hp (by simp [path])
  have hr := (h B (mem_of_mem_nhds hB) x).1
  have H := P.toProgram.evalJet_realizes_curves base (0 : X ⊕ C → Unit → ℝ) r () j
    (fun _ t => Sum.elim x (g (path j t))) (fun a => by
      simpa [r,base] using! query_cache_sliceJet x 0 (g B) (dc j) (fun t => g (path j t))
        (fun b => by simp [path]) hd a)
    (P.toProgram.hasDerivativeDataAt_of_standardRegularAt _ hr) (out o)
  rw [hz]
  apply H.right.unique
  refine (mm_deriv (A x) B j o).congr_of_eventuallyEq ?_
  have ht : Tendsto (path j) (𝓝 0) (𝓝 B) := by simpa [path] using! hp.continuousAt.tendsto
  filter_upwards [ht.eventually hB] with t ht
  exact (h _ ht x).2 o

private theorem coeff_deriv (M : Vec (Ix n m)) (i : Ix n m) (j : Ix m p) (o : Ix n p) :
    HasDerivAt (fun t : ℝ => coeff (M + t • basisEntry i) j o)
      (coefficientTensor (matrixProductPairing (K := ℝ) (m := n) (n := m) (p := p))
        (i,j,o)) 0 := by
  simp only [coefficientTensor,coefficientFlattening,matrixProductPairing_matrixUnit,coeff]
  by_cases he : j.2 = o.2
  · simp only [he, if_true, and_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simpa [basisEntry,Prod.ext_iff] using!
      (((hasDerivAt_id' (0:ℝ)).mul_const (basisEntry i (o.1,j.1))).const_add (M (o.1,j.1)))
  · simp only [he, if_false, and_false]
    exact hasDerivAt_const _ _

theorem second_variation
    {A : Vec X → Vec (Ix n m)} (hd : NoPolynomialRelation A)
    (P : Source (X ⊕ C) s) (out : Ix n p → Fin s)
    (r : X ⊕ C → Vec (Ix m p)) (hr : ∀ x, ∃ z, ∀ j o,
      forward r P.toProgram z (out o) j = coeff (A x) j o) :
    rectRank n m p ≤ 2 * P.toProgram.arithmeticCount := by
  let R (M : Vec (Ix n m)) (z : Vec (Slots s)) :=
    ∀ j o, forward r P.toProgram z (out o) j = coeff M j o
  let f (e : Ix m p × Ix n p) (v : Vec (Ix n m ⊕ Slots s)) :=
    forward r P.toProgram (v ∘ Sum.inr) (out e.2) e.1 - coeff (v ∘ Sum.inl) e.1 e.2
  have hf (e) : PolyExpr (f e) := by
    unfold f
    apply PolyExpr.sub
    · exact forward_is_polynomial r P.toProgram (fun v : Vec (Ix n m ⊕ Slots s) => v ∘ Sum.inr)
        (fun a => PolyExpr.coord (X:=Ix n m ⊕ Slots s) (Sum.inr a)) _ _
    unfold coeff
    by_cases he : e.1.2 = e.2.2
    · simp only [he, if_true]; exact PolyExpr.coord (X:=Ix n m ⊕ Slots s) (Sum.inl (e.2.1,e.1.1))
    · simp only [he, if_false]; exact PolyExpr.const 0
  have he (M z) : R M z ↔ ∀ i, f i (Sum.elim M z) = 0 := by
    simp only [R,f,Prod.forall,sub_eq_zero]
    rfl
  obtain ⟨x,z,dz,_,ht⟩ := Tangent.real_tangent hd f hf
    (fun x => (exists_congr (he (A x))).mp (hr x))
  let path (i : Ix n m) (t : ℝ) := z + t • dz i
  have dh (l i) : HasDerivAt (fun t => path i t l) (dz i l) 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const (dz i l)).const_add (z l))
  apply rectRank_le
  apply rectangularDecomposition_of_coefficientRankAtMost
  apply source_nonlinearRank_to_arithmeticRank P
  apply forward_rank r P.toProgram out path z (fun l i => dz i l) (by simp [path]) dh
  intro i j o
  have h : HasDerivAt (fun t : ℝ => forward r P.toProgram (path i t) (out o) j -
      coeff (A x + t • basisEntry i) j o) 0 0 := ht i (j,o)
  simpa only [sub_add_cancel,zero_add] using! h.fun_add (coeff_deriv (A x) i j o)

/-- Lemma 3.1. The topology, gate constants and output wires may all
depend on the fixed matrix B. The single exceptional set is null. -/
theorem lifting_lemma (F : ExpField L) (om : OMinimal L)
    {A : Vec X → Vec (Ix n m)} (hd : NoPolynomialRelation A) (ha : DefFamily L A)
    (p : ℕ) :
    ∀ᵐ B : Vec (Ix m p), ∀ s, EAC univ (fun x => mm (A x) B) s → rectRank n m p ≤ 2*s := by
  let bad (s : ℕ) (t : Shape X (Ix n p) s) := {B : Vec (Ix m p) |
    2 * t.2.1.val.toProgram.arithmeticCount < rectRank n m p ∧
    ∃ c, OnlineFamily A t.2.1.val t.2.2 B c}
  have hz : volume (⋃ s, ⋃ t, bad s t) = 0 := by
    apply measure_iUnion_null
    intro s
    apply measure_iUnion_null
    intro t
    by_cases h : 2 * t.2.1.val.toProgram.arithmeticCount < rectRank n m p
    · refine measure_mono_null (fun _ h => h.2) ((Tame.Regular.cells F om).null_if_no_section
        (R:=OnlineFamily A t.2.1.val t.2.2) (online_form F ha _ _) ?_)
      rintro V g ho ⟨B,hB⟩ hg
      obtain ⟨r,hr⟩ := first_variation t.2.1.val t.2.2 g (ho.mem_nhds hB) (hg B hB).2
        (fun D hD => (hg D hD).1)
      exact h.not_ge (second_variation hd _ _ r hr)
    · simp [bad,h]
  filter_upwards [show ∀ᵐ B, B ∉ ⋃ s, ⋃ t, bad s t from ae_iff.mpr (measure_mono_null (fun _ h => not_not.mp h) hz)] with B hB
  rintro s ⟨c,hc,_,he⟩
  obtain ⟨P,hP⟩ := exists_source_of_standardRegularAt c.program 0 (he 0 trivial).1
  have hs : P.toProgram.arithmeticCount ≤ s := by rw [hP]; exact hc
  obtain ⟨t,u,ht,hr,hv⟩ := bounded_shape P c.port hs
  by_contra! hlt
  refine hB (mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨t,
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 ht) hlt,u,fun x => ⟨hr x ?_,fun o => (hv x o).trans ?_⟩⟩⟩)
  · rw [hP]; exact (he x trivial).1
  · rw [hP]; exact congrFun (he x trivial).2 o

/-- Real exponential specialization, for a family definable using
ordered field operations, real parameters and the exponential. -/
theorem lifting_of_wilkie (wilkie : Wilkie)
    {A : Vec X → Vec (Ix n m)} (hd : NoPolynomialRelation A)
    (ha : ∀ (M : Language.{0,0}) [M.Structure ℝ], ExpField M → OMinimal M → DefFamily M A)
    (p : ℕ) :
    ∀ᵐ B : Vec (Ix m p), ∀ s, EAC univ (fun x => mm (A x) B) s → rectRank n m p ≤ 2*s := by
  obtain ⟨M,inst,F,o⟩ := wilkie
  exact lifting_lemma F o hd (ha M F o) p

end MatrixComplexity.TransformerCacheUpdates
