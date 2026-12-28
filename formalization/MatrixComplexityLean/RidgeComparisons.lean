import MatrixComplexityLean.RidgeReverse
import MatrixComplexityLean.RidgeThreeBlocks
import MatrixComplexityLean.RidgeSystems

/-! # All five finite comparisons in the two models -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

open Matrix ArithmeticFormula

variable {n d s t : ℕ} {ext : Bool} {U : Set (Data X)} {V : Set (Data I)}
  {f : Data X → Data I} {g : Data I → Data J}

open MatrixProductVerification.ReverseCompiler MatrixProductVerification.ReverseChain

def zeroQuery (x : Data (ResponseIn n d)) : Data (PredictionIn n d) :=
  Sum.elim x 0

theorem zero_free (n d : ℕ) : DF (zeroQuery (n:=n) (d:=d)) 0 := by
  apply hardwire
  rintro (i|i)
  · exact Or.inr ⟨i,fun _ => rfl⟩
  · exact Or.inl ⟨0,fun _ => rfl⟩

theorem along_query (x : Data (ResponseIn n d)) (i : Fin d) (t : ℝ) :
    prediction (fun a => zeroQuery x a + t * (Pi.single (Sum.inr i) (1:ℝ) :
      Data (PredictionIn n d)) a) () = t * weights x i := by
  let z : Data (PredictionIn n d) := fun a => zeroQuery x a + t *
    (Pi.single (Sum.inr i) (1:ℝ) : Data (PredictionIn n d)) a
  have he : train z = x := by ext; simp [train,z,zeroQuery,Pi.single_apply]
  have ha : ask z = Pi.single i t := by
    ext j
    by_cases h : j = i <;> simp [h,ask,z,zeroQuery,Pi.single_apply]
  change ask z ⬝ᵥ weights (train z) = _
  rw [he,ha,single_dotProduct]

theorem weights_of_prediction (hp : Gates ext univ (prediction (n:=n) (d:=d)) s) :
    Gates ext univ (weights (n:=n) (d:=d)) (5*s) := by
  obtain ⟨c,hc,ht,he⟩ := hp
  obtain ⟨P,hP⟩ := exists_source_of_standardRegularAt c.program 0 (he 0 trivial).1
  obtain ⟨R,hr,htr,hder⟩ := backward_spec P (c.port ())
  have hreg (x) : P.toProgram.StandardRegularAt x := by rw [hP]; exact (he x trivial).1
  have hg : Gates ext univ (R.value) (5*s) := by
    rw [hP] at hr htr
    refine ⟨R,hr.trans (Nat.mul_le_mul_left 5 hc),?_,fun x _ => ⟨(hder x (hreg x)).1,rfl⟩⟩
    rw [htr]
    exact ht.trans (by cases ext <;> simp <;> omega)
  apply ((hg.after (zero_free n d) (U:=univ) (fun _ _ => trivial)).view Sum.inr).congr
  intro x i
  let v : Data (PredictionIn n d) := Pi.single (.inr i) 1
  have h := (hder (zeroQuery x) (hreg _)).2 v
  have hdot : dot (R.value (zeroQuery x)) v = R.value (zeroQuery x) (.inr i) := by
    rw [dot,Fintype.sum_eq_single (.inr i)]
    · simp [v]
    · intro j hj; simp [v,Pi.single_apply,hj]
  have hval (t : ℝ) : P.toProgram.eval (fun a => zeroQuery x a + t * v a) (c.port ()) =
      t * weights x i := by
    rw [hP,← along_query x i t]
    exact congrFun (he _ trivial).2 ()
  simp only [hval,hdot] at h
  exact h.unique (by simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (weights x i))

theorem comparisons (ext : Bool) (n d N : ℕ) :
    predictionCost ext n d ≤ weightCost ext n d + (2*d-1) ∧
    weightCost ext n d ≤ 5 * predictionCost ext n d ∧
    weightCost ext n d ≤ solveCost ext (n+d) ∧
    multiplyCost ext N ≤ inverseCost ext (3*N) ∧
    solveCost ext N ≤ inverseCost ext N + (2*N^2-N) :=
  ⟨(prediction_of_weights (Gates.optimal ext (weights_work n d))).le,
    (weights_of_prediction (Gates.optimal ext (prediction_work n d))).le,
    (weights_of_solve (n:=n) (d:=d) (Gates.optimal ext (solve_work _))).le,
    (multiply_of_inverse (Gates.optimal ext (inversion_work (3*N)))).le,
    (solve_of_inversion (Gates.optimal ext (inversion_work N))).le⟩

end MatrixComplexity.RidgePrediction
