import MatrixComplexityLean.HigherProjection
import MatrixComplexityLean.MemoryRecomputationMixedCircuit
import MatrixComplexityLean.CircuitLocalRank

/-! # Allowing arbitrary real linear readout on the exponential trace -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open MemoryRecomputationAttention PreprocessedAttention
open private mixedDerivative_weighted_sum from MatrixComplexityLean.MemoryRecomputationMixedCircuit

theorem trace_mixed [Fintype X] {U : Set (Data X)} {z : Data X}
    (P : Source X n) (hr : P.toProgram.StandardRegularAt z)
    (hu : U ∈ 𝓝 z) (f : L → Scalar X) (h : ∀ k, shift U z (f k) ∈ traceSpace U z P)
    (l : I → Data X) (r : J → Data X) (T : I × J × L → ℝ)
    (he : ∀ i j k, ∃ (g : ℝ → ℝ) (a : ℝ), ∀ u v,
      f k (slice z (l i) (r j) u v) = g v + u * (a + v * T (i,j,k))) :
    CoefficientRankAtMost T (2*P.toProgram.nonlinearCount) := by
  let H := Fin (expLogTracePorts P).length
  let port : H → Fin n := (expLogTracePorts P).get
  let t := sourceTrace P id
  choose c hc using fun k => projection_of_mem t (h k)
  let w := fun k (u : H) => (c k u:ℝ)
  let left := fun x i => l i x
  let right := fun x j => r j x
  let jet := fun u => P.toProgram.evalJet z left right (port u)
  obtain ⟨ι,R,A,B,C,hR,hT⟩ := coefficientRankAtMost_mixedJet_twice_nonlinearCount
    P.toProgram z left right port
  refine ⟨ι,R,A,B,fun b k => ∑ u, w k u * C b u,hR,?_⟩
  rintro ⟨i,j,k⟩
  let F := fun u a b => t u (slice z (l i) (r j) a b)
  obtain ⟨g,a,hg⟩ := he i j k
  have hlocal : (fun p : ℝ × ℝ => ∑ u, w k u * F u p.1 p.2) =ᶠ[𝓝 ((0:ℝ),0)]
      fun p => (g p.2 - f k z + ∑ u, w k u * t u z) + p.1 * (a + p.2 * T (i,j,k)) := by
    filter_upwards [slice_mem hu (l i) (r j)] with p hp
    have hh := hc k _ hp
    rw [hg] at hh
    simp only [mul_sub,Finset.sum_sub_distrib] at hh
    dsimp [w,F]
    linarith
  have hJ (u : H) : SliceJet (F u) (jet u).value ((jet u).left i) ((jet u).right j)
      ((jet u).mixed i j) :=
    P.toProgram.evalJet_realizes z left right i j (P.toProgram.hasDerivativeDataAt_of_standardRegularAt z hr)
      (port u)
  have hder := mixedDerivative_eq_coefficient_of_local_formula (fun a b => ∑ u, w k u * F u a b)
    (fun b => g b - f k z + ∑ u, w k u * t u z) a (T (i,j,k)) hlocal
  rw [← hder,mixedDerivative_weighted_sum F (w k) jet i j hJ]
  have hz (u) : (jet u).mixed i j = ∑ b ∈ R, A b i * B b j * C b u := hT (i,j,u)
  simp only [hz,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun _ _ => by ring

end MatrixComplexity.TensorAttention
