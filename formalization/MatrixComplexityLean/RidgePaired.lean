import MatrixComplexityLean.RidgeSeries

/-! # Recording exponential pairs and clearing rational denominators -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]


variable {P : Type} [Algebra ℝ K] [Fintype X] {U : Set (X → ℝ)}
  {A : Chart U K} {V : Filtered P K} {D : Frame I J L K} {S T : Bank I J L K}
  {f g : Scalar X}

def liftChart {E : Type} [Field E] [Algebra ℝ E] (A : Chart U K) (σ : K →ₐ[ℝ] E) :
    Chart U E where
  val f := σ (A.val f)
  const c := by rw [A.const,σ.commutes]
  eq_iff h g := σ.injective.eq_iff.trans (A.eq_iff h g)
  add h g := by rw [A.add h g,map_add]
  mul h g := by rw [A.mul h g,map_mul]

structure Paired (A : Chart U K) (V : Filtered P K) (D : Frame I J L K) (S : Bank I J L K)
    (f : Scalar X) : Prop where
  analytic : On U f
  arg : V.Ready D S (A.val f)
  out : V.Logged D S (A.val (fun x => Real.exp (f x)))

namespace Paired

theorem mono (h : Paired A V D S f) (he : S ⊆ T) : Paired A V D T f :=
  ⟨h.analytic,h.arg.mono he,h.out.mono he⟩

theorem const (a : ℝ) : Paired A V D S (fun _ => a) := by
  constructor
  · exact on_const _
  · rw [A.const]; exact (V.frozen_real D _).plain.ready
  · rw [A.const]
    exact (V.frozen_real D _).logged ((map_ne_zero _).mpr (Real.exp_ne_zero _))

theorem congr (h : Paired A V D S f) (ho : IsOpen U) (he : EqOn f g U) :
    Paired A V D S g := by
  have hg := AnalyticOnNhd.congr ho h.analytic he
  refine ⟨hg,?_,?_⟩
  · rw [← (A.eq_iff h.analytic hg).mpr he]; exact h.arg
  · rw [← (A.eq_iff (on_exp h.analytic) (on_exp hg)).mpr
      (fun x hx => congrArg Real.exp (he hx))]
    exact h.out

theorem add (h : Paired A V D S f) (k : Paired A V D S g) : Paired A V D S (f + g) := by
  refine ⟨h.analytic.add k.analytic,?_,?_⟩
  · change V.Ready D S (A.val (fun x => f x + g x))
    rw [A.add h.analytic k.analytic]
    exact h.arg.add k.arg
  · simp only [Pi.add_apply,Real.exp_add,A.mul (on_exp h.analytic) (on_exp k.analytic)]
    exact h.out.mul k.out

theorem neg (h : Paired A V D S f) (hu : U.Nonempty) : Paired A V D S (-f) := by
  have hn := on_exp h.analytic
  refine ⟨h.analytic.neg,?_,?_⟩
  · rw [show -f = fun x => 0 - f x by ext; simp,A.sub (on_const _) h.analytic]
    exact (const (A:=A) 0).arg.sub h.arg
  · simp only [Pi.neg_apply,Real.exp_neg,← one_div]
    rw [A.div (on_const _) hn (fun x _ => Real.exp_ne_zero _) hu,A.const,map_one,one_div]
    exact h.out.inv

theorem nat (h : Paired A V D S f) (n : ℕ) : Paired A V D S (n • f) := by
  induction n with
  | zero => rw [zero_smul]; exact const _
  | succ _ ih => rw [succ_nsmul]; exact ih.add h

theorem int (h : Paired A V D S f) (hu : U.Nonempty) (z : ℤ) : Paired A V D S (z • f) := by
  cases z with
  | ofNat n => exact_mod_cast h.nat n
  | negSucc n =>
    rw [Int.negSucc_eq,neg_smul,← Nat.cast_add_one,natCast_zsmul]
    exact (h.nat (n+1)).neg hu

theorem exp_nsmul (A : Chart U K) (hf : On U f) (n : ℕ) :
    A.val (fun x => Real.exp ((n • f) x)) = (A.val (fun x => Real.exp (f x))) ^ n := by
  induction n with
  | zero => simp [A.const]
  | succ n ih =>
    have ha : On U (n • f) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      exact hf.const_smul
    simp only [succ_nsmul,Pi.add_apply,Real.exp_add,A.mul (on_exp ha) (on_exp hf),ih,pow_succ]

theorem rat (h : Paired A V D S f) (hu : U.Nonempty) (q : ℚ) : Paired A V D S (q • f) := by
  have hq : q.den • (q • f) = q.num • f := by
    rw [← Nat.cast_smul_eq_nsmul ℚ,← Int.cast_smul_eq_zsmul ℚ,smul_smul]
    rw [mul_comm,Rat.mul_den_eq_num]
  have hg : On U (q • f) := by
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    exact h.analytic.const_smul
  refine ⟨hg,?_,?_⟩
  · rw [← Rat.cast_smul_eq_qsmul ℝ]
    change V.Ready D S (A.val (fun x => (q : ℝ)*f x))
    rw [A.mul (on_const _) h.analytic,A.const]
    exact h.arg.smul _
  · apply Filtered.Logged.root (n:=q.den) _ q.den_pos
    rw [← exp_nsmul A hg,hq]
    exact (h.int hu _).out

def space (A : Chart U K) (V : Filtered P K) (D : Frame I J L K) (S : Bank I J L K)
    (hu : U.Nonempty) : Submodule ℚ (Scalar X) where
  carrier := {f | Paired A V D S f}
  zero_mem' := const 0
  add_mem' h k := h.add k
  smul_mem' q _ h := h.rat hu q

theorem span {ι : Type} {F : ι → Scalar X} {x₀ : X → ℝ} (ho : IsOpen U) (hx : x₀ ∈ U)
    (hh : ∀ i, Paired A V D S (F i))
    (hm : shift U x₀ f ∈ Submodule.span ℚ (range (fun i => shift U x₀ (F i)))) :
    Paired A V D S f := by
  have hsub : Submodule.span ℚ (range (fun i => shift U x₀ (F i))) ≤
      space A V D S ⟨_,hx⟩ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply ((hh i).add (const (-(F i x₀)))).congr ho
    intro x hu
    change F i x + -F i x₀ = shift U x₀ (F i) x
    rw [shift_apply hu]
    rfl
  have hv : Paired A V D S (shift U x₀ f) := hsub hm
  apply (hv.add (const (f x₀))).congr ho
  intro x hu
  change shift U x₀ f x + f x₀ = f x
  rw [shift_apply hu,sub_add_cancel]

end Paired

end MatrixComplexity.RidgePrediction
