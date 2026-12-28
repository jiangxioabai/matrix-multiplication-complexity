import MatrixComplexityLean.TopTubeRelation
import MatrixComplexityLean.TopEmbedding

/-! # Strict decisions are stable under second-order perturbations of every entry -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]

variable {g m n b r c d l : ℕ} {rev : Bool} {F V B : Type} [Fintype F] [Fintype V] [Fintype B]

theorem flip_cont (rev : Bool) : Continuous (flipBatch (r := r) (c := c) (d := d) rev) := by
  apply continuous_pi
  rintro (i|j) <;> cases rev <;> simp [flipBatch] <;> fun_prop

theorem flip_invol (rev : Bool) (x : Data (Batch r c d)) :
    flipBatch rev (flipBatch rev x) = x := by
  funext i; cases i <;> cases rev <;> simp [flipBatch]

theorem flip_offset (rev : Bool) (x y z : Data (Batch r c d)) (t : ℝ) :
    flipBatch rev (x + offset y t z) =
      flipBatch rev x + offset (flipBatch rev y) t (flipBatch rev z) := by
  funext i; cases i <;> cases rev <;> simp [flipBatch,offset] <;> ring

def cross (x a : Data (Batch r c d)) (t : ℝ) (i : Fin r) (j : Fin c) :=
  ∑ k, (a (.inl (i,k)) * x (.inr (j,k)) + x (.inl (i,k)) * a (.inr (j,k)) +
    t*t * a (.inl (i,k)) * a (.inr (j,k)))

theorem perturb_score (x a : Data (Batch r c d)) (t : ℝ) (i : Fin r) (j : Fin c) :
    similarity (x + (t*t) • a) i j = similarity x i j + t*(t * cross x a t i j) := by
  simp only [similarity,cross,Finset.mul_sum,← Finset.sum_add_distrib,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem trigger {P : Data (Batch r c d) → Data Y} (hp : Target P l rev)
    {R : Type} [Fintype R] (e : R → Fin r) (a : R → Fin c) (H : Finset (Fin c))
    (hh : H.card = l) (ha : ∀ i, a i ∉ H) :
    ∃ p : Data Y → Prop, ∀ x : Data (Batch r c d),
      (∀ i, ∀ j ∈ H, similarity x (e i) (a i) < similarity x (e i) j) →
      ((∀ i, ∀ j ∉ H, j ≠ a i → similarity x (e i) j < similarity x (e i) (a i)) →
        ∀ᶠ y in 𝓝 (flipBatch rev x), p (P y)) ∧
      ((∃ i, ∃ j ∉ H, similarity x (e i) (a i) < similarity x (e i) j) →
        ∀ᶠ y in 𝓝 (flipBatch rev x), ¬p (P y)) := by
  choose q hq using fun i => hp.2 (e i) (a i) H hh (ha i)
  refine ⟨fun y => ∀ i, q i y,?_⟩
  intro x hx
  let f := flipBatch (r := r) (c := c) (d := d) rev
  have near (i j k) (h : similarity x i j < similarity x i k) :
      ∀ᶠ y in 𝓝 (flipBatch rev x), similarity (f y) i j < similarity (f y) i k :=
    (isOpen_lt ((similarity_continuous i j).comp (flip_cont rev))
      ((similarity_continuous i k).comp (flip_cont rev))).mem_nhds (by
        simp only [Set.mem_setOf_eq,Function.comp_apply,flip_invol]; exact h)
  have hh' : ∀ᶠ y in 𝓝 (flipBatch rev x), ∀ i, ∀ j ∈ H,
      similarity (f y) (e i) (a i) < similarity (f y) (e i) j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hj : j ∈ H
    · exact (near _ _ _ (hx i j hj)).mono fun _ hy _ => hy
    · exact Eventually.of_forall fun _ h => (hj h).elim
  constructor
  · intro h
    have hw : ∀ᶠ y in 𝓝 (flipBatch rev x), ∀ i, ∀ j ∉ H, j ≠ a i →
        similarity (f y) (e i) j < similarity (f y) (e i) (a i) := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hj : j ∉ H ∧ j ≠ a i
      · exact (near _ _ _ (h i j hj.1 hj.2)).mono fun _ hy _ _ => hy
      · exact Eventually.of_forall fun _ h j' => (hj ⟨h,j'⟩).elim
    filter_upwards [hh',hw] with y hy hw'
    intro i
    rw [← flip_invol rev y,(hq i _ (hy i))]
    intro j hj
    by_cases he : j = a i
    · subst j; exact ⟨le_rfl,fun _ => le_rfl⟩
    · exact ⟨(hw' i _ hj he).le,fun e => ((hw' i _ hj he).ne e).elim⟩
  · rintro ⟨i,j,hj,h⟩
    filter_upwards [hh',near _ _ _ h] with y hy h'
    intro he
    have hi := he i
    rw [← flip_invol rev y,(hq i _ (hy i))] at hi
    exact (hi j hj).1.not_gt h'

theorem tube_neighborhood (T : Tensor I J L)
    {Ω : Set (Data (I ⊕ J) × Data L × ℝ × Data X)} (h : Ω ∈ 𝓝 (0,0,0,0)) :
    ∃ U : Set (Data (I ⊕ J)), ∃ E : Set (Data X),
    IsOpen U ∧ U.Nonempty ∧ IsOpen E ∧ E.Nonempty ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u ∈ U, ∀ a ∈ E, ∀ z,
      dist z (joinedValue T u) ≤ 8*t → (u,z,t,a) ∈ Ω := by
  obtain ⟨U,V,hU,h0,hV,hV0,h₁⟩ := mem_nhds_prod_iff'.mp h
  obtain ⟨B,C,hB,hB0,hC,hC0,h₂⟩ := mem_nhds_prod_iff'.mp (hV.mem_nhds hV0)
  obtain ⟨W,E,hW,hW0,hE,hE0,h₃⟩ := mem_nhds_prod_iff'.mp (hC.mem_nhds hC0)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds hB0)
  have hc := joinedValue_continuous T
  have hz : joinedValue T 0 = 0 := by ext; simp [joinedValue,bilinearValue]
  refine ⟨U ∩ (joinedValue T) ⁻¹' Metric.ball 0 (r/2),E,
    hU.inter (Metric.isOpen_ball.preimage hc),⟨_,h0,?_⟩,hE,⟨_,hE0⟩,?_⟩
  · change joinedValue T 0 ∈ Metric.ball 0 (r/2)
    rw [hz]; exact Metric.mem_ball_self (half_pos hr)
  filter_upwards [Ioo_mem_nhdsGT (show 0 < r/16 by positivity),
    mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hW0)] with t ht ht'
  intro u hu a ha z hh
  have hd := Metric.mem_ball.mp (show joinedValue T u ∈ Metric.ball 0 (r/2) from hu.2)
  exact h₁ ⟨hu.1,h₂ ⟨hb (Metric.mem_ball.mpr ((dist_triangle z (joinedValue T u) 0).trans_lt
    (by linarith [ht.2]))),h₃ ⟨ht',ha⟩⟩⟩

end MatrixComplexity.BatchedTop1
