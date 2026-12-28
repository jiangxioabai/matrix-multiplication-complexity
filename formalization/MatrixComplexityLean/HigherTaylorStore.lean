import MatrixComplexityLean.HigherPlan
import MatrixComplexityLean.HigherProjection
import MatrixComplexityLean.LocalPolynomialSimulation

/-! # Free postprocessing of every polynomial in the rational trace space -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


namespace Nonscalar

variable {U V W : Space X} {f g : Val X} {t : ℕ}

open AnalyticTaylor ExactPolynomialAttention.JetCircuit
open PreprocessedAttention
variable [Fintype X] {b : Data X} {Ω : Set (Data X)}

def sectionAt (b z : Data X) (f : Val X) : ℝ → ℝ :=
  fun t => f (line b (fun i => z i - b i) t)

structure Stored (W : Space X) (b : Data X) (f : Val X) : Prop where
  analytic : ∀ z, AnalyticAt ℝ (sectionAt b z f) 0
  mem : ∀ k : Fin 4, (fun z => PowerSeries.coeff k.val (series 0 (sectionAt b z f))) ∈ W

theorem Stored.add (hf : Stored W b f) (hg : Stored W b g) : Stored W b (f+g) := by
  refine ⟨fun z => (hf.analytic z).fun_add (hg.analytic z),fun k => ?_⟩
  have he (z) : series 0 (sectionAt b z (f+g)) =
      series 0 (sectionAt b z f) + series 0 (sectionAt b z g) :=
    series_add (hf.analytic z) (hg.analytic z)
  simp_rw [he,map_add]
  exact W.add_mem (hf.mem k) (hg.mem k)

theorem Stored.scale (hf : Stored W b f) (c : ℝ) : Stored W b (c • f) := by
  refine ⟨fun z => analyticAt_const.fun_mul (hf.analytic z),fun k => ?_⟩
  have he (z) : series 0 (sectionAt b z (c • f)) =
      PowerSeries.C c * series 0 (sectionAt b z f) := series_scale c (hf.analytic z)
  simp_rw [he,PowerSeries.coeff_C_mul]
  exact W.smul_mem c (hf.mem k)

theorem stored_const (p : Plan s W) (c : ℝ) : Stored W b (fun _ => c) :=
  ⟨fun _ => analyticAt_const,fun k => p.const (PowerSeries.coeff k.val (series 0 (fun _ => c)))⟩

theorem Stored.local_eq (hf : Stored W b f) (h : ∀ᶠ z in 𝓝 b, f z = g z) : Stored W b g := by
  have hh (z : Data X) : sectionAt b z f =ᶠ[𝓝 0] sectionAt b z g := by
    have ht : Tendsto (line b (fun i => z i-b i)) (𝓝 0) (𝓝 b) := by
      simpa using (line_continuous b (fun i => z i-b i)).continuousAt (x:=0) |>.tendsto
    exact ht.eventually h
  refine ⟨fun z => (hf.analytic z).congr (hh z),fun k => ?_⟩
  simp_rw [fun z => series_congr (hh z).symm]
  exact hf.mem k

theorem Stored.recover (hf : Stored W b f) (hd : LineDegree f 3) : f ∈ W := by
  have he : f = ∑ k : Fin 4, fun z => PowerSeries.coeff k.val (series 0 (sectionAt b z f)) := by
    funext z
    let v := fun i => z i-b i
    obtain ⟨p,hp,h⟩ := hd b v
    have hs : sectionAt b z f = fun t => p.eval t := funext h
    have hu := PowerSeries.eval₂_trunc_eq_sum_range (1:ℝ) (RingHom.id ℝ) 4 (p:PowerSeries ℝ)
    rw [PowerSeries.trunc_coe_eq_self (show p.natDegree < 4 from Nat.lt_succ_of_le hp)] at hu
    change p.eval 1 = ∑ j ∈ Finset.range 4, _ at hu
    simp only [RingHom.id_apply,one_pow,mul_one] at hu
    rw [Finset.sum_apply,hs,series_polynomial,
      Fin.sum_univ_eq_sum_range (fun k => PowerSeries.coeff k (p:PowerSeries ℝ)) 4,← hu,← h]
    simp only [v,line_translate_one]
  rw [he]
  exact W.sum_mem fun k _ => hf.mem k

theorem trace_stored (p : Plan s W) (ho : Ω ∈ 𝓝 b) (P : Source X t)
    (h : ∀ i, Stored W b (fun x => P.toProgram.eval x i))
    (hf : shift Ω b f ∈ traceSpace Ω b P) : Stored W b f := by
  have hs : Stored W b (shift Ω b f) := by
    generalize shift Ω b f = y at hf ⊢
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨i,rfl⟩ := hg
      apply ((h ((expLogTracePorts P).get i)).add
        (stored_const p (-(sourceTrace P id i b)))).local_eq
      filter_upwards [ho] with x hx
      rw [shift_apply hx,sub_eq_add_neg]
      rfl
    | zero => exact stored_const p 0
    | add _ _ _ _ ih ik => exact ih.add ik
    | smul c g _ ih =>
      rw [← Rat.cast_smul_eq_qsmul ℝ]
      exact ih.scale _
  apply (hs.add (stored_const p (f b))).local_eq
  filter_upwards [ho] with x hx
  rw [Pi.add_apply,shift_apply hx,sub_add_cancel]

theorem store_program (P : Source X t) (hreg : P.toProgram.StandardRegularAt b)
    (hc : P.toProgram.arithmeticCount ≤ s) :
    ∃ W, Plan (Fintype.card X + jetCost 3*s) W ∧
      ∀ i, Stored W b (fun x => P.toProgram.eval x i) := by
  obtain ⟨c,hw,hdf,hz⟩ := df_translate b
  let d := compileOn 3 c id b P
  obtain ⟨_,he,hh,hfree⟩ := compileOn_spec 3 c id b P
  let G := fun (z : Data X) (p : Fin t × Fin 4) => evaluate 3 b (fun i => z i - b i) P p.1 p.2
  have hg : DF G (Fintype.card X + jetCost 3 * s) := by
    apply df_code (c:= d.view (fun p : Fin t × Fin 4 => .inr p))
    · exact hfree.mpr (hdf rfl)
    · intro z
      funext p
      simp only [Code.value_view,d,he,(hz z trivial).2,id_eq]
      rfl
    · rw [Code.arithmeticCount_view,show d.arithmeticCount = _ from hh]
      exact Nat.add_le_add hw ((emittedOperations_le _ _ _).trans (Nat.mul_le_mul_left _ hc))
  obtain ⟨W,hw',ht⟩ := of_df hg
  refine ⟨W,hw',fun i => ⟨fun z => (evaluateSeries_germ P b
    (fun j => z j - b j) hreg i).analytic,fun k => ?_⟩⟩
  have hm := ht (i,k)
  simp only [G,evaluate_eq_truncate_evaluateSeries,truncate,
    ← (evaluateSeries_germ P b _ hreg i).correct] at hm
  exact hm

end Nonscalar

end MatrixComplexity.TensorAttention
