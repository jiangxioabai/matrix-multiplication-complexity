import MatrixComplexityLean.TopGuards

/-! # Compact sublevels on bounded parts of open arithmetic paths -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


variable {n : ℕ} {Z : Type} {F : Filter Z} [F.NeBot] {M : ℝ}

theorem avoid_zero {f : Z → ℝ} {a : ℝ} (hf : Tendsto f F (𝓝 a))
    (h : ∀ᶠ x in F, f x ≠ 0 ∧ ((f x)⁻¹)^2 ≤ M) : a ≠ 0 := by
  have hb : 1 ≤ M * a^2 := by
    apply ge_of_tendsto (tendsto_const_nhds.mul (hf.pow 2))
    filter_upwards [h] with z hz
    calc
      1 = (f z)⁻¹^2 * (f z)^2 := by rw [← mul_pow,inv_mul_cancel₀ hz.1,one_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_right hz.2 (sq_nonneg _)
  intro he
  norm_num [he] at hb

theorem regular_limit (P : Program X n) {x : Data X} {z : Z → Data X}
    (hz : Tendsto z F (𝓝 x)) (h : ∀ᶠ i in F, P.StandardRegularAt (z i) ∧
      ∀ u ∈ guards P, (diff (P.eval (z i)) u)⁻¹^2 ≤ M) :
    P.StandardRegularAt x := by
  induction P with
  | empty => trivial
  | push P g ih =>
    have hh : ∀ᶠ i in F, (P.push g).StandardRegularAt (z i) ∧
        ∀ u ∈ guards P ++ guardOf g, (diff (P.eval (z i)) u)⁻¹^2 ≤ M := by
      filter_upwards [h] with i hi
      refine ⟨hi.1,fun u hu => ?_⟩
      rw [← lift_diff P g]
      exact hi.2 _ (List.mem_map_of_mem hu)
    have hp := ih (hh.mono fun _ hi =>
      ⟨hi.1.1,fun u hu => hi.2 u (List.mem_append_left _ hu)⟩)
    refine ⟨hp,?_⟩
    have hcont (j) : Tendsto (fun i => P.eval (z i) j) F (𝓝 (P.eval x j)) :=
      (P.contDiffAt_eval (order := 1) _ hp j).continuousAt.tendsto.comp hz
    cases g
    case unary op a =>
      by_cases he : op = Unary.exp
      · exact Or.inl he
      have hpos : ∀ᶠ i in F, op = Unary.log ∧ 0 < P.eval (z i) a :=
        hh.mono fun _ hi => Or.resolve_left hi.1.2 he
      refine Or.inr ⟨hpos.exists.choose_spec.1,lt_of_le_of_ne
        (ge_of_tendsto (hcont a) (hpos.mono fun _ hi => hi.2.le)) ?_⟩
      symm
      apply avoid_zero (M := M) (hcont a)
      filter_upwards [hh,hpos] with i hi hx
      exact ⟨hx.2.ne',by simpa [diff] using hi.2 (a,none) (by simp [guardOf,he])⟩
    case binary op a b =>
      by_cases he : op = Binary.mul
      · exact Or.inl he
      have hne : ∀ᶠ i in F, op = Binary.div ∧ P.eval (z i) b ≠ 0 :=
        hh.mono fun _ hi => Or.resolve_left hi.1.2 he
      refine Or.inr ⟨hne.exists.choose_spec.1,avoid_zero (M := M) (hcont b) ?_⟩
      filter_upwards [hh,hne] with i hi hx
      exact ⟨hx.2,by simpa [diff] using hi.2 (b,none) (by simp [guardOf,he])⟩
    all_goals trivial

theorem safe_limit (P : ArithmeticPath X) {x : Data X} {z : Z → Data X}
    (hz : Tendsto z F (𝓝 x))
    (h : ∀ᶠ i in F, Safe P (z i) ∧ barrier P (z i) ≤ M) :
    Safe P x := by
  have hb : ∀ᶠ i in F, ∀ u ∈ protectedGaps P, (diff (P.program.eval (z i)) u)⁻¹^2 ≤ 2*M := by
    filter_upwards [h] with i hi
    exact fun u hu => (single_gap _ _ _ hu).trans (mul_le_mul_of_nonneg_left hi.2 zero_le_two)
  have hp := regular_limit (M := 2*M) P.program hz
    ((h.and hb).mono fun _ hi => ⟨hi.1.1.1,fun u hu => hi.2 u (List.mem_append_left _ hu)⟩)
  refine ⟨hp,?_⟩
  rintro ⟨a,b,s⟩ ht
  let v := fun y => P.program.eval y a - P.program.eval y b
  have hc : Tendsto (fun i => v (z i)) F (𝓝 (v x)) :=
    (gap_cont P.program hp (a,some b)).tendsto.comp hz
  have he : ∀ᶠ i in F, s.strictHolds (v (z i)) := h.mono fun _ hi => hi.1.2 _ ht
  have hn (hg : (a,some b) ∈ protectedGaps P) : v x ≠ 0 :=
    avoid_zero (M := 2*M) hc ((h.and hb).mono fun _ hi =>
      ⟨safe_ne _ _ hi.1.1 _ hg,hi.2 _ hg⟩)
  cases s
  · exact lt_of_le_of_ne (le_of_tendsto hc (he.mono fun _ hi => LT.lt.le hi))
      (hn (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_,ht,rfl⟩)))
  · trivial
  · exact lt_of_le_of_ne (ge_of_tendsto hc (he.mono fun _ hi => LT.lt.le hi))
      (hn (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_,ht,rfl⟩))).symm

end MatrixComplexity.BatchedTop1
