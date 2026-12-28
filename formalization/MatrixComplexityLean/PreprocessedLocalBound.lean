import MatrixComplexityLean.PreprocessedLifting
import MatrixComplexityLean.PreprocessedProjection
import MatrixComplexityLean.WeightedProductRanks
import MatrixComplexityLean.CircuitLocalRank

/-! # Uniform exceptional keys for arbitrary local query circuits -/

noncomputable section

namespace MatrixComplexity.PreprocessedAttention

open FirstOrder MatrixProductVerification AnalyticRank ReverseCompiler BilinearAlgorithms
  Tame Functional CircuitWork Set MeasureTheory Filter DeltaRule
open scoped Matrix Topology

variable {L : Language.{0,0}} [L.Structure ℝ] {b n d s : ℕ}
  {U : Set (Query b d)} {x₀ : Query b d} {k : Keys n d} {v : Fin (n+1) → ℝ}

theorem differences_def (F : ExpField L) (b n d : ℕ) :
    ScoreDef L (differences (n:=n) (d:=d) b) := by
  intro Z y q hy hq o
  simp only [differences,Matrix.mul_apply,queries,referenceKeyDifferences,Matrix.of_apply,keyMatrix]
  exact F.finsum _ fun a => definable_binary_comp F.ops.mul (hq (o.1,a))
    (definable_binary_comp F.ops.sub (hy (o.2.succ,a)) (hy (0,a)))

def queryUnit (i : QPort b d) : Query b d :=
  fun p => Matrix.single i.1 i.2 (1:ℝ) p.1 p.2

def keyUnit (j : Fin (d+1) × Fin n) : Keys n d :=
  fun p => tailKeyUnit j p.1 p.2

theorem differences_mixed (x : Query b d) (k : Keys n d) :
    mixedScore (differences b) x k queryUnit keyUnit =
      coefficientTensor (matrixProductPairing (K:=ℝ) (m:=b) (n:=d+1) (p:=n)) := by
  funext e
  let Q := queries x
  let K := referenceKeyDifferences (keyMatrix k)
  let A := Matrix.single e.1.1 e.1.2 (1:ℝ)
  let B := Matrix.single e.2.1.1 e.2.1.2 (1:ℝ)
  let o := e.2.2
  have hunit : coefficientTensor (matrixProductPairing (K:=ℝ) (m:=b) (n:=d+1) (p:=n)) e =
      (A * B) o.1 o.2 := by
    change matrixProductPairing (matrixUnit (K:=ℝ) e.1.1 e.1.2)
      (matrixUnit e.2.1.1 e.2.1.2) (matrixUnit o.1 o.2) = _
    rw [matrixProductPairing_matrixUnit,matrix_unit_product e.1 e.2.1 o]; rfl
  rw [hunit]
  unfold mixedScore
  apply mixedDerivative_eq_coefficient_of_local_formula _
    (fun t => (Q * (K + t • B)) o.1 o.2) ((A*K) o.1 o.2)
  apply Eventually.of_forall
  intro u
  change ((Q + u.1 • A) * referenceKeyDifferences (keyMatrix k + u.2 • tailKeyUnit e.2.1)) o.1 o.2 = _
  rw [referenceKeyDifferences_add_tailKeyUnit,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_add A,
    Matrix.mul_smul]
  rfl

theorem differences_hard (x : Query b d) (n : ℕ) :
    HardMixed (differences (n:=n) b) univ x queryUnit keyUnit (rectRank b (d+1) n) := by
  intro k _ m h
  rw [differences_mixed] at h
  exact rectRank_le (rectangularDecomposition_of_coefficientRankAtMost h)

theorem projection_all_ports (ho : IsOpen U)
    (hc : IsPreconnected U) (hx : x₀ ∈ U)
    (hk : GenericPreprocessedKeys k) (hv : ∃ j l, v j ≠ v l)
    (P : Source (QPort b d) s) (out : Fin b → Fin s)
    (hr : ∀ x ∈ U, P.toProgram.StandardRegularAt x)
    (he : ∀ x ∈ U, ∀ i, P.toProgram.eval x (out i) = answer b k v x i) :
    HasProjection (differences b) x₀ U k P := by
  let port (i : Fin s) (x : Query b d) := P.toProgram.eval x i
  have hm (o : Fin b × Fin n) : shift U x₀ (fun x => differences b k x o) ∈
      Submodule.span ℚ (range (fun i => shift U x₀ (port i))) := by
    refine Submodule.span_mono ?_ (differences_in_trace ho hc hx hk hv P out hr he o)
    rintro _ ⟨i,rfl⟩
    exact ⟨(expLogTracePorts P).get i,rfl⟩
  choose B hB using fun o => projection_of_mem port (hm o)
  exact ⟨B,fun q hq o => hB o q hq⟩

def Cheap (b : ℕ) (k : Keys n d) (v : Fin (n+1) → ℝ) (U : Set (Query b d)) : Prop :=
  GenericPreprocessedKeys k ∧ (∃ j l, v j ≠ v l) ∧
    ∃ s, 2*s < rectRank b (d+1) n ∧ EAC U (answer b k v) s

theorem Cheap.restrict {W : Set (Query b d)} (h : Cheap b k v U) (hw : W ⊆ U) :
    Cheap b k v W := by
  obtain ⟨hk,hv,t,ht,he⟩ := h
  exact ⟨hk,hv,t,ht,he.restrict hw⟩

theorem cheap_null (F : ExpField L) (om : OMinimal L)
    (n : ℕ) (ho : IsOpen U) (hne : U.Nonempty) :
    volume {k : Keys n d | ∃ v, Cheap b k v U} = 0 := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp ho x hx
  let W := Metric.ball x ε
  have hw : x ∈ W := Metric.mem_ball_self hε
  let good (s : ℕ) (k : Keys n d) (P : Source (QPort b d) s) :=
    GenericPreprocessedKeys k ∧ ∃ (v : Fin (n+1) → ℝ) (out : Fin b → Fin s),
      (∃ j l, v j ≠ v l) ∧ (∀ z ∈ W, P.toProgram.StandardRegularAt z) ∧
      ∀ z ∈ W, ∀ i, P.toProgram.eval z (out i) = answer b k v z i
  have hr : ∀ t k (P : Source (QPort b d) t), k ∈ univ → good t k P →
      P.toProgram.StandardRegularAt x ∧ HasProjection (differences b) x W k P := by
    rintro t k P _ ⟨hk,v,out,hv,hr,he⟩
    exact ⟨hr _ hw,projection_all_ports Metric.isOpen_ball (convex_ball x ε).isPreconnected
      hw hk hv P out hr he⟩
  have hz := lifting_principle F om (differences_def F b n d) definable_univ
    (Metric.isOpen_ball.mem_nhds hw) (differences_hard x n) good hr
  apply measure_mono_null _ hz
  rintro k ⟨v,hk,hv,t,ht,c,hc,_,he⟩
  obtain ⟨P,hP⟩ := exists_source_of_standardRegularAt c.program x (he x hx).1
  refine ⟨trivial,c.length,P,?_,hk,v,c.port,hv,?_,?_⟩
  · rw [hP]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hc) ht
  · intro q hq
    rw [hP]
    exact (he q (hsub hq)).1
  · intro q hq i
    rw [hP]
    exact congrFun (he q (hsub hq)).2 i

def LocalLower (k : Keys n d) (b : ℕ) : Prop :=
  ∀ v : Fin (n+1) → ℝ, (∃ i j, v i ≠ v j) → ∀ U : Set (Query b d), IsOpen U → U.Nonempty →
    ∀ s, EAC U (answer b k v) s → rectRank b (d+1) n ≤ 2*s

/-- Theorem 2.2, local part. N = n+1 and the width is d+1.
All real value vectors are quantified after the exceptional set. -/
theorem uniform_local_lower (wilkie : Wilkie)
    (n d : ℕ) :
    ∃ Z : Set (Keys n d), volume Z = 0 ∧ ∀ k ∉ Z, ∀ b : ℕ, LocalLower k b := by
  obtain ⟨L,inst,F,om⟩ := wilkie
  have h (b : ℕ) := exists_uniform_null_exceptional_keys volume
    (fun (k : Keys n d) v (_ : Unit) U => Cheap b k v U)
    (by intro k v u U W hw hc; exact hc.restrict hw) (fun _ _ => cheap_null F om n)
  choose Z hz hZ using h
  refine ⟨nonGenericKeySet (n+1) d ∪ ⋃ b, Z b,
    measure_union_null (volume_nonGenericKeySet _ _) (measure_iUnion_null hz),?_⟩
  intro k hk b v hv U ho hne s he
  have hg : GenericPreprocessedKeys k := by
    by_contra hbad
    exact hk (Or.inl hbad)
  have hn : k ∉ Z b := fun h => hk (Or.inr (mem_iUnion.mpr ⟨b,h⟩))
  exact le_of_not_gt (fun hs => hZ b k hn v () U ho hne ⟨hg,hv,s,hs,he⟩)

end MatrixComplexity.PreprocessedAttention
