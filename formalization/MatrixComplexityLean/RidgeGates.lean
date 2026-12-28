import MatrixComplexityLean.RidgeSeparation

/-! # Charging at most four dictionary slots to a scalar instruction -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

open PreprocessedAttention MatrixProductVerification.ReverseCompiler

variable {P E : Type} [Field E] [Algebra ℝ E] [Algebra ℝ K] [Fintype X]
  {U : Set (X → ℝ)} {x₀ : X → ℝ} {A : Chart U E} {V : Filtered P K}
  {D : Frame I J L K} {S T : Bank I J L K} {n : ℕ}

section Arithmetic

variable {x y : K}

theorem slot (D : Frame I J L K) (S : Bank I J L K) (x : K) :
    ∃ T : Bank I J L K, S ⊆ T ∧ T.card ≤ S.card + 1 ∧ (D.slope x,D.slope x) ∈ T := by
  classical
  exact ⟨insert _ S,Finset.subset_insert _ _,Finset.card_insert_le _ _,Finset.mem_insert_self _ _⟩

theorem pay_mul (hx : V.Ready D S x) (hy : V.Ready D S y) :
    ∃ T : Bank I J L K, S ⊆ T ∧ T.card ≤ S.card + 2 ∧ V.Ready D T (x*y) := by
  classical
  let p := (D.slope x,D.slope y)
  let q := (D.slope y,D.slope x)
  let T := insert p (insert q S)
  have h : S ⊆ T := (Finset.subset_insert q S).trans (Finset.subset_insert p _)
  refine ⟨T,h,?_,(hx.mono h).mul (hy.mono h) (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)

theorem pay_div (hx : V.Ready D S x) (hy : V.Ready D S y) (hn : y ≠ 0) :
    ∃ T : Bank I J L K, S ⊆ T ∧ T.card ≤ S.card + 4 ∧ V.Ready D T (x/y) := by
  obtain ⟨A,hA,h₁,hp⟩ := slot D S y
  obtain ⟨B,hB,h₂,hq⟩ := slot D A y⁻¹
  have hv := ((((hy.mono hA).log hn hp).inv).mono hB).ready hq
  obtain ⟨T,hT,h₃,ht⟩ := pay_mul (hx.mono (hA.trans hB)) hv
  rw [div_eq_mul_inv]
  exact ⟨T,(hA.trans hB).trans hT,by omega,ht⟩

end Arithmetic

variable {Q : Source X n} {σ : E →ₐ[ℝ] K}

private theorem logne : Unary.log ≠ Unary.exp := by
  intro h
  have he := congrFun (congrArg Unary.value h) (0 : ℝ)
  simp [Unary.log,Unary.exp] at he

private theorem divne : Binary.div ≠ Binary.mul := by
  intro h
  have he := congrFun (congrFun (congrArg Binary.value h) (1 : ℝ)) (2 : ℝ)
  norm_num [Binary.div,Binary.mul] at he

def Step (B : Chart U K) (V : Filtered P K) (D : Frame I J L K) (S : Bank I J L K)
    (Q : Source X n) (g : Instruction X n) : Prop :=
  ∃ T : Bank I J L K, T.card ≤ S.card + 4*g.toGate.arithmeticCost ∧ Complete B V D T (Q.push g)

theorem exp_step (j : Fin n) (ho : IsOpen U) (hx : x₀ ∈ U) (ha : Variations A x₀)
    (hr : Regular U Q) (hn : Chosen A σ V D (Q.push (.exp j)))
    (hc : Complete (liftChart A σ) V D S Q) : Step (liftChart A σ) V D S Q (.exp j) := by
  let B := liftChart A σ
  let y := fun x => Real.exp (wire Q j x)
  have he := analytic hr j
  have hne : B.val y ≠ 0 := B.ne (on_exp he) (fun _ _ => Real.exp_ne_zero _) ⟨_,hx⟩
  have hal := hn.alternative ha ho hx hr hc (wire Q j) (by
    intro δ θ hδ hprev hnew
    have h := hδ.rule _ he
    change δ (A.val y) = 0 at hnew
    change δ (A.val y) / A.val y - δ (values A Q j) = _ at h
    rw [hnew,hprev,zero_div,sub_zero] at h
    exact (map_eq_zero_iff _ (algebraMap ℝ E).injective).mp h.symm)
  have hpair : Paired B V D S (wire Q j) :=
    hal.elim (fun h => ⟨he,hc.1 j,h.logged hne⟩) id
  obtain ⟨T,hT,hb,hs⟩ := slot D S (B.val y)
  refine ⟨T,hb.trans (by simp [Instruction.toGate,Gate.arithmeticCost]),
    hc.push hT ((hpair.out.mono hT).ready hs) ?_⟩
  intro i hi
  simp [gateTracePorts] at hi
  subst i; exact hpair.mono hT

theorem log_step (j : Fin n) (ho : IsOpen U) (hx : x₀ ∈ U) (ha : Variations A x₀)
    (hr : Regular U (Q.push (.log j))) (hn : Chosen A σ V D (Q.push (.log j)))
    (hc : Complete (liftChart A σ) V D S Q) : Step (liftChart A σ) V D S Q (.log j) := by
  let B := liftChart A σ
  let f := wire (Q.push (.log j)) 0
  have hf : On U f := analytic hr 0
  have hp (x) (hu : x ∈ U) : 0 < wire Q j x := ((hr x hu).2.resolve_left logne).2
  have hq : Regular U Q := fun x hu => (hr x hu).1
  have he := analytic hq j
  have hex : EqOn (fun x => Real.exp (f x)) (wire Q j) U := fun x hu => Real.exp_log (hp x hu)
  have hal := hn.alternative ha ho hx hq hc f (by
    intro δ θ hδ hprev hnew
    have h := hδ.rule _ hf
    change δ (A.val f) = 0 at hnew
    have hz : δ (A.val (wire Q j)) = 0 := hprev j
    rw [Chart.defect,(A.eq_iff (on_exp hf) he).mpr hex,hz,hnew,zero_div,sub_zero] at h
    exact (map_eq_zero_iff _ (algebraMap ℝ E).injective).mp h.symm)
  obtain ⟨T,hT,hb,hs⟩ := slot D S (B.val (wire Q j))
  have h0 : V.Ready D T (B.val f) := (hal.elim (fun h => h.plain.ready) Paired.arg).mono hT
  refine ⟨T,hb.trans (by simp [Instruction.toGate,Gate.arithmeticCost]),hc.push hT h0 ?_⟩
  intro i hi
  simp [gateTracePorts] at hi
  subst i
  refine ⟨hf,h0,?_⟩
  change V.Logged D T (B.val (fun x => Real.exp (f x)))
  rw [(B.eq_iff (on_exp hf) he).mpr hex]
  exact ((hc.1 j).mono hT).log (B.ne he (fun x hu => (hp x hu).ne') ⟨_,hx⟩) hs

theorem one_step (g : Instruction X n) (ho : IsOpen U) (hx : x₀ ∈ U) (ha : Variations A x₀)
    (hr : Regular U (Q.push g)) (hn : Chosen A σ V D (Q.push g))
    (hi : ∀ i, V.Plain D (σ (inputs A i)))
    (hc : Complete (liftChart A σ) V D S Q) : Step (liftChart A σ) V D S Q g := by
  let B := liftChart A σ
  have hq : Regular U Q := fun x hu => (hr x hu).1
  cases g with
  | exp a => exact exp_step a ho hx ha hq hn hc
  | log a => exact log_step a ho hx ha hr hn hc
  | constant c =>
    exact ⟨S,Nat.le_add_right _ _,hc.push (Finset.Subset.refl _) (Paired.const c).arg
      (by simp [gateTracePorts])⟩
  | input i =>
    exact ⟨S,Nat.le_add_right _ _,hc.push (Finset.Subset.refl _) (hi i).ready
      (by simp [gateTracePorts])⟩
  | add a b =>
    refine ⟨S,Nat.le_add_right _ _,hc.push (Finset.Subset.refl _) ?_ (by simp [gateTracePorts])⟩
    change V.Ready D S (B.val (fun x => wire Q a x + wire Q b x))
    rw [B.add (analytic hq a) (analytic hq b)]
    exact (hc.1 a).add (hc.1 b)
  | sub a b =>
    refine ⟨S,Nat.le_add_right _ _,hc.push (Finset.Subset.refl _) ?_ (by simp [gateTracePorts])⟩
    change V.Ready D S (B.val (fun x => wire Q a x - wire Q b x))
    rw [B.sub (analytic hq a) (analytic hq b)]
    exact (hc.1 a).sub (hc.1 b)
  | mul a b =>
    obtain ⟨T,hT,hb,ht⟩ := pay_mul (hc.1 a) (hc.1 b)
    refine ⟨T,hb.trans (by simp [Instruction.toGate,Gate.arithmeticCost]),
      hc.push hT ?_ (by simp [gateTracePorts])⟩
    change V.Ready D T (B.val (fun x => wire Q a x * wire Q b x))
    rw [B.mul (analytic hq a) (analytic hq b)]
    exact ht
  | div a b =>
    have hne (x) (hu : x ∈ U) : wire Q b x ≠ 0 := ((hr x hu).2.resolve_left divne).2
    obtain ⟨T,hT,hb,ht⟩ := pay_div (hc.1 a) (hc.1 b) (B.ne (analytic hq b) hne ⟨_,hx⟩)
    refine ⟨T,hb.trans (by simp [Instruction.toGate,Gate.arithmeticCost]),
      hc.push hT ?_ (by simp [gateTracePorts])⟩
    change V.Ready D T (B.val (fun x => wire Q a x / wire Q b x))
    rw [B.div (analytic hq a) (analytic hq b) hne ⟨_,hx⟩]
    exact ht

theorem register_dictionary (ho : IsOpen U) (hx : x₀ ∈ U) (ha : Variations A x₀)
    (hr : Regular U Q) (hn : Chosen A σ V D Q)
    (hi : ∀ i, V.Plain D (σ (inputs A i))) :
    ∃ S : Bank I J L K, S.card ≤ 4 * Q.toProgram.arithmeticCount ∧ Complete (liftChart A σ) V D S Q := by
  induction Q with
  | empty => exact ⟨∅,Nat.zero_le _,fun i => Fin.elim0 i,fun j => Fin.elim0 j⟩
  | push prev g ih =>
    obtain ⟨S,hb,hc⟩ := ih (fun x hu => (hr x hu).1) hn.tail
    obtain ⟨T,ht,hq⟩ := one_step g ho hx ha hr hn hi hc
    refine ⟨T,?_,hq⟩
    rw [Source.toProgram,Program.arithmeticCount,mul_add]
    exact ht.trans (Nat.add_le_add_right hb _)

end MatrixComplexity.RidgePrediction
