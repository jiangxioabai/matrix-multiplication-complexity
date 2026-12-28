import MatrixComplexityLean.HigherVariation

/-! # A linear number of mixed rank terms for arbitrary regular circuits -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}

open RidgePrediction

variable [CharZero K] [Fintype X] {U : Set (Data X)} {x₀ : Data X} {A : Chart U K}
  {a₁ : I → Diff K} {b₁ : J → Diff K} {c₁ : L → Diff K}
  {S T : Bank I J L K} {P : Source X n}

open private logne divne from MatrixComplexityLean.RidgeGates

theorem recorded_step (g : Instruction X n) (hx : x₀ ∈ U)
    (h : Twists A x₀ a₁ b₁ c₁) (hr : Regular U (P.push g))
    (hc : Recorded A (mixed a₁ b₁ c₁) S P) :
    ∃ T : Bank I J L K, T.card ≤ S.card + 4*g.toGate.arithmeticCost ∧
      Recorded A (mixed a₁ b₁ c₁) T (P.push g) := by
  have hq : Regular U P := fun x hu => (hr x hu).1
  let F := mixed a₁ b₁ c₁
  cases g with
  | constant c =>
    refine ⟨S,Nat.le_add_right _ _,hc.push (Finset.Subset.refl _) ?_⟩
    change (neutral K).Ready F S (A.val (fun _ => c))
    rw [A.const]
    exact ((neutral K).frozen_real F c).plain.ready
  | input i => exact ⟨S,Nat.le_add_right _ _,hc.push (Finset.Subset.refl _) (h.input i)⟩
  | add a b =>
    refine ⟨S,Nat.le_add_right _ _,hc.push (Finset.Subset.refl _) ?_⟩
    change (neutral K).Ready F S (A.val (fun x => wire P a x + wire P b x))
    rw [A.add (analytic hq a) (analytic hq b)]
    exact (hc a).add (hc b)
  | sub a b =>
    refine ⟨S,Nat.le_add_right _ _,hc.push (Finset.Subset.refl _) ?_⟩
    change (neutral K).Ready F S (A.val (fun x => wire P a x - wire P b x))
    rw [A.sub (analytic hq a) (analytic hq b)]
    exact (hc a).sub (hc b)
  | mul a b =>
    obtain ⟨T,hT,hb,ht⟩ := pay_mul (hc a) (hc b)
    refine ⟨T,hb.trans (by simp [Instruction.toGate,Gate.arithmeticCost]),hc.push hT ?_⟩
    change (neutral K).Ready F T (A.val (fun x => wire P a x * wire P b x))
    rw [A.mul (analytic hq a) (analytic hq b)]
    exact ht
  | div a b =>
    have hne (x) (hu : x ∈ U) : wire P b x ≠ 0 := ((hr x hu).2.resolve_left divne).2
    obtain ⟨T,hT,hb,ht⟩ := pay_div (hc a) (hc b) (A.ne (analytic hq b) hne ⟨_,hx⟩)
    refine ⟨T,hb.trans (by simp [Instruction.toGate,Gate.arithmeticCost]),hc.push hT ?_⟩
    change (neutral K).Ready F T (A.val (fun x => wire P a x / wire P b x))
    rw [A.div (analytic hq a) (analytic hq b) hne ⟨_,hx⟩]
    exact ht
  | exp a =>
    let y := A.val (fun x => Real.exp (wire P a x))
    have hn : y ≠ 0 := A.ne (on_exp (analytic hq a)) (fun _ _ => (Real.exp_pos _).ne') ⟨_,hx⟩
    obtain ⟨T,hT,hb,hp⟩ := slot F S y
    refine ⟨T,hb.trans (by simp [Instruction.toGate,Gate.arithmeticCost]),hc.push hT ?_⟩
    refine ⟨(F.paid_log hn hp).mp ?_,by simp [neutral]⟩
    rw [show F.logCross y = _ from h.rule (analytic hq a)]
    exact ((hc a).mono hT).paid
  | log a =>
    let f := wire (P.push (.log a)) 0
    have hf : On U f := analytic hr 0
    have hp (x) (hu : x ∈ U) : 0 < wire P a x := ((hr x hu).2.resolve_left logne).2
    have he := analytic hq a
    have e := (A.eq_iff (on_exp hf) he).mpr (fun x hu => Real.exp_log (hp x hu))
    obtain ⟨T,hT,hb,hp'⟩ := slot F S (A.val (wire P a))
    refine ⟨T,hb.trans (by simp [Instruction.toGate,Gate.arithmeticCost]),hc.push hT ?_⟩
    refine ⟨?_,by simp [neutral]⟩
    rw [← h.rule hf,e]
    exact (F.paid_log (A.ne he (fun _ hx => (hp _ hx).ne') ⟨_,hx⟩) hp').mpr ((hc a).mono hT).paid

theorem record_program (hx : x₀ ∈ U) (h : Twists A x₀ a₁ b₁ c₁)
    (hr : Regular U P) : ∃ S : Bank I J L K, S.card ≤ 4 * P.toProgram.arithmeticCount ∧
      Recorded A (mixed a₁ b₁ c₁) S P := by
  induction P with
  | empty => exact ⟨∅,Nat.zero_le _,fun i => Fin.elim0 i⟩
  | push prev g ih =>
    obtain ⟨S,hb,hc⟩ := ih (fun x hu => (hr x hu).1)
    obtain ⟨T,ht,hq⟩ := recorded_step g hx h hr hc
    refine ⟨T,?_,hq⟩
    rw [Source.toProgram,Program.arithmeticCount,mul_add]
    exact ht.trans (Nat.add_le_add_right hb _)

theorem mixed_rank (ho : IsOpen U) (hx : x₀ ∈ U) (h : Twists A x₀ a₁ b₁ c₁)
    (f : Scalar X) (hc : EAC U (fun x (_ : Unit) => f x) s) :
    CoefficientRankAtMost (fun e : I × J × L =>
      a₁ e.1 (b₁ e.2.1 (c₁ e.2.2 (A.val f)))) (12*s) := by
  obtain ⟨C,hs,_,he⟩ := hc
  obtain ⟨Q,hQ⟩ := exists_source_of_standardRegularAt C.program x₀ (he _ hx).1
  have hr : Regular U Q := fun x hx => by rw [hQ]; exact (he _ hx).1
  obtain ⟨S,hS,hv⟩ := record_program hx h hr
  have ha := analytic hr (C.port ())
  have eq : EqOn (wire Q (C.port ())) f U := fun x hx => by
    rw [wire,hQ]; exact congrFun (he x hx).2 ()
  have hh := Bank.rank (hv (C.port ())).paid.abc
  rw [(A.eq_iff ha (AnalyticOnNhd.congr ho ha eq)).mpr eq] at hh
  simp only [mixed,Frame.cross,Derivation.coe_zero,Pi.zero_apply,zero_div,sub_zero,add_zero] at hh
  rw [hQ] at hS
  change C.program.arithmeticCount ≤ s at hs
  obtain ⟨ι,t,a,b,c,ht,h⟩ := hh
  exact ⟨ι,t,a,b,c,by omega,h⟩

end MatrixComplexity.TensorAttention
