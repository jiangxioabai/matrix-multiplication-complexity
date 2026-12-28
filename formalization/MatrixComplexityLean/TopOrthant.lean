import MatrixComplexityLean.TopCharts

/-! # Arithmetic comparison paths for a translated orthant and its encoded predictions -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]

abbrev Border (T : Tensor I J L) (r : ℕ) :=
  T ∈ closure {S | CoefficientRankAtMost S r}

theorem read_continuous : Continuous (fun p : Data A × Data L => Sum.elim p.1 p.2) := by
  apply continuous_pi
  rintro (i|i)
  · exact (continuous_apply _).comp continuous_fst
  · exact (continuous_apply _).comp continuous_snd

def Patch (T : Tensor I J L) (D : Set (Data (Triple I J L))) : Prop :=
  IsOpen D ∧ ∃ u, Sum.elim u (joinedValue T u) ∈ D

theorem patch_open (T : Tensor I J L) {D : Set (Data (Triple I J L))} (h : Patch T D) :
    IsOpen {u | Sum.elim u (joinedValue T u) ∈ D} :=
  h.1.preimage (read_continuous.comp (continuous_id.prodMk (joinedValue_continuous T)))

theorem slice_open {D : Set (Data (A ⊕ L))} (h : IsOpen D) (u : Data A) :
    IsOpen {z | Sum.elim u z ∈ D} :=
  h.preimage (read_continuous.comp (continuous_const.prodMk continuous_id))

theorem slack_tendsto (w : L → ℕ) (hw : ∀ j, 0 < w j) :
    Tendsto (unsignedPowerSlack w) (𝓝[>] (0:ℝ)) (𝓝 (0 : Data L)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hc : ContinuousAt (fun t : ℝ => t ^ w i) 0 := (continuous_id.pow _).continuousAt
  simpa only [zero_pow (hw i).ne'] using! hc.tendsto.mono_left nhdsWithin_le_nhds

theorem tail_conclusions [DecidableEq L] {T : Tensor I J L} {w : X → Wire (Triple I J L)}
    {U : Set (Data (I ⊕ J))} {tree : ArithmeticDecisionTree X 0}
    (tail : OperandOrthantPathTail tree (chartOf T w) U)
    {D : Set (Data (Triple I J L))} (hd : IsOpen D)
    (hu : ∀ u ∈ U, Sum.elim u (joinedValue T u) ∈ D) :
    ∃ (u : Data (I ⊕ J)) (z : Data L), Sum.elim u z ∈ D ∧
      tail.path.realized (Wire.encode w u z) ∧ Fintype.card L ≤ comparisons tail.path ∧
      Border T (2 * nonlinear tail.path) := by
  classical
  have he := slack_tendsto tail.weight tail.weight_pos
  have h : Tendsto (fun t => joinedValue T tail.base + unsignedPowerSlack tail.weight t)
      (𝓝[>] (0:ℝ)) (𝓝 (joinedValue T tail.base)) := by
    simpa using (tendsto_const_nhds (x := joinedValue T tail.base)).add he
  obtain ⟨t,ht,hm⟩ := (tail.realized_on_tail.and (h ((slice_open hd tail.base).mem_nhds
    (hu _ tail.base_mem)))).exists
  rw [chart_value] at ht
  refine ⟨tail.base,_,hm,ht,tail.comparisonCount_le,?_⟩
  exact tail.mem_rankClosure_of_affineClaimSlices T leftDir rightDir
    (fun _ x i => Wire.slope (tangentLeft T tail.base i) (w x))
    (fun _ x j => Wire.slope (tangentRight T tail.base j) (w x))
    (fun _ => chart_slice T w tail.base _)

/-- Theorem 3.2. An open set needs only one graph point. The same path
witnesses both lower bounds, including for an empty operand space. -/
theorem translated_orthant (T : Tensor I J L) (tree : ArithmeticDecisionTree (Triple I J L) 0)
    (hr : IsRationalDecisionTree tree) (D : Set (Data (Triple I J L))) (hd : Patch T D)
    (hc : ∀ u z, Sum.elim u z ∈ D → (tree.accepts .empty (Sum.elim u z) ↔
      ∀ j, joinedValue T u j ≤ z j)) :
    ∃ P ∈ tree.paths .empty [], ∃ x ∈ D, P.realized x ∧
      Fintype.card L ≤ comparisons P ∧ Border T (2 * nonlinear P) := by
  classical
  let w : Triple I J L → Wire (Triple I J L) := Wire.take
  obtain ⟨tail⟩ := translatedOrthant_exists_operandPathTail tree hr (chartOf T w)
    (joinedValue T) (Wire.encode w) (fun u => {z | Sum.elim u z ∈ D}) (chart_value T w)
    (patch_open T hd) hd.2 (fun u hu => ⟨slice_open hd.1 u,hu⟩) (fun u _ => hc u)
  obtain ⟨u,z,hu,hp,hc',hb⟩ := tail_conclusions tail hd.1 (fun _ hx => hx)
  exact ⟨tail.path,tail.path_mem,_,hu,hp,hc',hb⟩

theorem prediction_orthant {T : Tensor I J L} {tree : ArithmeticDecisionTree X 0}
    (hr : IsRationalDecisionTree tree) {F : Data X → Data Y}
    (hs : Solves tree univ F) (hf : FiniteOutput F)
    (w : X → Wire (Triple I J L)) (pred : Data Y → Prop)
    (D : Set (Data (Triple I J L))) (hd : Patch T D)
    (hc : ∀ u z, Sum.elim u z ∈ D → (pred (F (Wire.encode w u z)) ↔
      ∀ j, joinedValue T u j ≤ z j)) :
    ∃ P ∈ tree.paths .empty [], ∃ x, P.realized x ∧
      Fintype.card L ≤ comparisons P ∧ Border T (2 * nonlinear P) := by
  classical
  obtain ⟨tail⟩ := hs.orthant_tail hr hf (chartOf T w) (joinedValue T) (Wire.encode w) pred
    (chart_value T w) (patch_open T hd) hd.2 (fun u => {z | Sum.elim u z ∈ D})
    (fun u hu => ⟨slice_open hd.1 u,hu⟩) (fun u _ => hc u)
  obtain ⟨u,z,_,hp,hc',hb⟩ := tail_conclusions tail hd.1 (fun _ hx => hx)
  exact ⟨tail.path,tail.path_mem,_,hp,hc',hb⟩

end MatrixComplexity.BatchedTop1
