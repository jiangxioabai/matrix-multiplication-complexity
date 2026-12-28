import MatrixComplexityLean.MemoryPivots

/-! # Recovering ordinary rank from continuous families of measurements -/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention

open CircuitWork ArithmeticInputCode MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler
open Set

variable {n d q : ℕ}

open DeltaRule Filter Module
open scoped Topology

variable {m k r : ℕ} {I J K F R : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [Fintype R]

theorem independent_decodes {O : Type} [Fintype O] [DecidableEq O]
    (w : O → O → ℝ) (hw : LinearIndependent ℝ w) :
    ∃ B : (O → ℝ) →ₗ[ℝ] (O → ℝ), ∀ x, B (fun i => scorePairing (w i) x) = x := by
  let H : (O → ℝ) →ₗ[ℝ] (O → ℝ) := LinearMap.pi fun i => scorePairing (w i)
  have hk : LinearMap.ker H = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hu : Submodule.span ℝ (range w) ≤ LinearMap.ker (scorePairing x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have hi : scorePairing (w i) x = 0 := congrFun (LinearMap.mem_ker.mp hx) i
      apply LinearMap.mem_ker.mpr
      change (∑ j, x j * w i j) = 0
      change (∑ j, w i j * x j) = 0 at hi
      simpa only [mul_comm] using hi
    rw [hw.span_eq_top_of_card_eq_finrank' (by simp)] at hu
    change x = 0
    funext i
    have he : (∑ j, x j * (if j = i then 1 else 0)) = 0 :=
      LinearMap.mem_ker.mp (hu (Submodule.mem_top (x := fun j => if j = i then 1 else 0)))
    simpa using he
  obtain ⟨B,hB⟩ := H.exists_leftInverse_of_injective hk
  exact ⟨B,fun x => DFunLike.congr_fun hB x⟩

theorem Access.full [Fintype I] [Fintype K] {p : F → I × K} (h : Access J R p)
    (hs : Function.Surjective p) :
    Nonempty (CoefficientDecomposition
      (rectangularCoefficients (I := I) (J := J) (K := K)) R) := by
  classical
  choose e he using hs
  obtain ⟨w,hc,h0,hd⟩ := h.restrict e
  have heq : w 0 = (Pi.basisFun ℝ (I × K) : I × K → I × K → ℝ) := by
    funext f o
    simp only [h0,Function.comp_apply,he,Pi.basisFun_apply,Pi.single_apply,eq_comm]
  have hi : LinearIndependent ℝ (w 0) := heq.symm ▸ (Pi.basisFun _ _).linearIndependent
  have hw : ContinuousAt w 0 := continuousAt_pi.mpr fun f => continuousAt_pi.mpr (hc f)
  obtain ⟨t,ht,hi'⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    (hw.continuousWithinAt.eventually hi.eventually)).exists
  obtain ⟨D⟩ := hd t ht
  obtain ⟨B,hB⟩ := independent_decodes (w t) hi'
  have he' : rectangularCoefficients (I := I) (J := J) (K := K) =
      fun x y => B (measured J (w t) x y) := by
    funext x y
    rw [← hB (rectangularCoefficients x y)]
    congr 1
    funext i
    exact measured_projection (⊤ : Submodule ℝ (I × K → ℝ)) x y ⟨w t i,trivial⟩
  rw [he']
  exact ⟨linear_readout D B⟩

theorem Access.stack {L : Type} [Fintype L] [DecidableEq L]
    {p : L → F → I × K} (h : ∀ i, Access J R (p i)) :
    Access J (L × R) (fun z : L × F => p z.1 z.2) := by
  choose w hc h0 hd using h
  refine ⟨fun t z => w z.1 t z.2,fun z => hc z.1 z.2,fun z => h0 z.1 z.2,?_⟩
  intro t ht
  let D (i : L) := Classical.choice (hd i t ht)
  refine ⟨{
    left := fun r => (D r.1).left r.2
    right := fun r => (D r.1).right r.2
    output := fun r z => if r.1 = z.1 then (D r.1).output r.2 z.2 else 0
    computes := ?_ }⟩
  rintro x y ⟨i,f⟩
  rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
  · simpa [measured] using (D i).computes x y f
  · intro j _ hne
    simp [hne]
  · simp

/-- Identifying rows and columns, with possible collisions. -/
theorem Access.merge [Fintype I] [Fintype K] {U V : Type} [DecidableEq U] [DecidableEq V]
    {p : F → I × K} (h : Access J R p) (a : I → U) (b : K → V) :
    Access J R (fun e => (a (p e).1,b (p e).2)) := by
  obtain ⟨w,hc,h0,hd⟩ := h
  let A := fun u => Finset.univ.filter (fun i => a i = u)
  let B := fun v => Finset.univ.filter (fun j => b j = v)
  let z (t : ℝ) (f : F) (o : U × V) := ∑ i ∈ A o.1, ∑ j ∈ B o.2, w t f (i,j)
  refine ⟨z,?_,?_,?_⟩
  · intro f o
    unfold z
    exact tendsto_finsetSum _ (fun _ _ => tendsto_finsetSum _ (fun _ _ => hc _ _))
  · intro f o
    have he (i : I) (j : K) : w 0 f (i,j) =
        if (p f).1 = i then if (p f).2 = j then 1 else 0 else 0 := by
      simp only [h0,Prod.ext_iff]
      split_ifs <;> grind
    simp only [z,he,← Finset.ite_sum_zero,Finset.sum_ite_eq,Prod.ext_iff]
    simp [A,B]
    <;> split_ifs <;> grind
  intro t ht
  obtain ⟨D⟩ := hd t ht
  refine ⟨{
    left := fun r x => ∑ i ∈ A x.1, D.left r (i,x.2)
    right := fun r y => ∑ j ∈ B y.2, D.right r (y.1,j)
    output := D.output
    computes := ?_ }⟩
  intro x y f
  have he : measured J (z t) x y f =
      ∑ i ∈ A x.1, ∑ j ∈ B y.2, measured J (w t) (i,x.2) (y.1,j) f := by
    by_cases e : x.2 = y.1 <;> simp [measured,e,z]
  rw [he]
  simp only [D.computes]
  conv_lhs =>
    arg 2
    ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro r _
  simp only [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

def crossed (p : F → I × K) (e : F × F) : (I × K) × (K × I) :=
  (((p e.1).1,(p e.2).2),((p e.1).2,(p e.2).1))

theorem Access.square {p : F → I × K} (h : Access J R p) :
    Access (J × J) (R × R) (crossed p) := by
  obtain ⟨w,hc,h0,hd⟩ := h
  let z (t : ℝ) (e : F × F) (o : (I × K) × (K × I)) :=
    w t e.1 (o.1.1,o.2.1) * w t e.2 (o.2.2,o.1.2)
  refine ⟨z,fun _ _ => (hc _ _).mul (hc _ _),?_,?_⟩
  · intro e o
    simp only [z,h0,crossed,Prod.ext_iff]
    split_ifs <;> simp_all <;> grind
  intro t ht
  obtain ⟨D⟩ := hd t ht
  refine ⟨{
    left := fun r x => D.left r.1 (x.1.1,x.2.1) * D.right r.2 (x.2.2,x.1.2)
    right := fun r y => D.right r.1 (y.1.1,y.2.1) * D.left r.2 (y.2.2,y.1.2)
    output := fun r e => D.output r.1 e.1 * D.output r.2 e.2
    computes := ?_ }⟩
  intro x y e
  have he : measured (J × J) (z t) x y e =
      measured J (w t) (x.1.1,x.2.1) (y.1.1,y.2.1) e.1 *
      measured J (w t) (y.2.2,y.1.2) (x.2.2,x.1.2) e.2 := by
    simp only [measured,z,Prod.ext_iff]
    split_ifs <;> simp_all <;> grind
  rw [he,D.computes,D.computes,Fintype.sum_mul_sum,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end MatrixComplexity.MemoryRecomputationAttention
