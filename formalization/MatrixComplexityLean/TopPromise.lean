import MatrixComplexityLean.TopUnequal

/-! # Density of distinct scores and square-work bounds on every dense promise -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


open AsymptoticCosts DeltaRule

variable {n d c r s : ℕ} {rat : Bool}

def distinctRows (n d : ℕ) : Set (Data (Batch n n d)) :=
  {x | ∀ i, Function.Injective (similarity x i)}

theorem dense_distinct (n d : ℕ) [NeZero d] : Dense (distinctRows n d) := by
  let Q := {p : Fin n × Fin n × Fin n // p.2.1 ≠ p.2.2}
  let U (q : Q) : Set (Data (Batch n n d)) :=
    {x | similarity x q.val.1 q.val.2.1 ≠ similarity x q.val.1 q.val.2.2}
  have ho (q : Q) : IsOpen (U q) := isOpen_ne_fun (similarity_continuous ..)
    (similarity_continuous ..)
  have hd (q : Q) : Dense (U q) := by
    obtain ⟨⟨i,j,k⟩,hne⟩ := q
    change j ≠ k at hne
    letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    have ha (l : Fin n) : AnalyticOnNhd ℝ (fun x : Data (Batch n n d) =>
        similarity x i l) univ :=
      fun x _ => Finset.analyticAt_fun_sum _ fun z _ =>
        ((ContinuousLinearMap.proj (R := ℝ) (.inl (i,z))).analyticAt x).mul
          ((ContinuousLinearMap.proj (R := ℝ) (.inr (l,z))).analyticAt x)
    intro x
    by_contra he
    have h : (fun y : Data (Batch n n d) => similarity y i j) =ᶠ[𝓝 x]
        fun y => similarity y i k := by
      rw [mem_closure_iff_frequently,not_frequently] at he
      exact he.mono fun y hy => not_not.mp hy
    have ht := (ha j).eqOn_of_preconnected_of_eventuallyEq (ha k)
      isPreconnected_univ (mem_univ x) h (mem_univ (ray j (fun _ => 1)))
    simp [ray_score,hne.symm] at ht
  apply (dense_iInter_of_isOpen ho hd).mono
  intro x hx i j k he
  by_contra hn
  exact mem_iInter.mp hx (⟨(i,j,k),hn⟩ : Q) he

theorem Fits.restrict {F : Data X → Data Y} (h : Fits rat univ F s c)
    (D : Set (Data X)) : Fits rat D F s c := by
  obtain ⟨T,ht,⟨h1,h2⟩,hw,hc⟩ := h
  refine ⟨T,ht,⟨fun x _ => h1 x trivial,?_⟩,fun P hp x _ => hw P hp x trivial,
    fun P hp x _ => hc P hp x trivial⟩
  intro P hp
  obtain ⟨o,ho⟩ := h2 P hp
  exact ⟨o,fun x _ => ho x trivial⟩

def promiseWork (rat : Bool) (n d : ℕ) (D : Set (Data (Batch n n d))) : ℝ :=
  if h : n = 0 then 0 else
    letI : NeZero n := ⟨h⟩
    (workMin rat D predict:ℝ)

theorem square_promise (wilkie : Wilkie)
    (rat : Bool)
    (D : ∀ n, Set (Data (Batch n n n)))
    (hd : ∀ᶠ n in atTop, Dense (D n)) :
    SharpGrowth (fun n => promiseWork rat n n (D n)) ω := by
  refine ⟨(top_upper zero_le_one zero_le_one zero_le_one rat).reduce ?_,
    factor*12,by have := factor_pos; positivity,?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    letI : NeZero n := ⟨by omega⟩
    rw [side_unit,top_eq,promiseWork,dif_neg (by omega)]
    obtain ⟨c,hc⟩ := work_attained (scan_upper rat n n n univ).fits
    exact Nat.cast_le.mpr (hc.restrict _).work_le
  filter_upwards [hd,eventually_ge_atTop 32] with n h hn
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨c,hc⟩ := work_attained (scan_upper rat n n n (D n)).fits
  have hh := dense_cost wilkie (task_predict ..) h hc hn le_rfl
  rw [promiseWork,dif_neg (by omega)]
  convert hh using 1
  unfold charge
  rw [mul_comm,← Real.rpow_add_one (show (n:ℝ) ≠ 0 by positivity),sub_add_cancel]

theorem square_distinct (wilkie : Wilkie)
    (rat : Bool) :
    PowerGrowth (fun n => promiseWork rat n n (distinctRows n n)) ω := by
  apply SharpGrowth.power
  apply square_promise wilkie rat (fun n => distinctRows n n)
  filter_upwards [eventually_ge_atTop 1] with n hn
  letI : NeZero n := ⟨by omega⟩
  exact dense_distinct n n

end MatrixComplexity.BatchedTop1
