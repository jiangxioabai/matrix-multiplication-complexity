import MatrixComplexityLean.HigherExponential
import MatrixComplexityLean.HigherDescent

/-! # Selecting a matrix product by three infinitesimal twists -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}

open RidgePrediction DeltaRule

variable {U : Set (Data (Input (m+1) d))} {x₀ : Data (Input (m+1) d)}
  {A : Chart U K}

variable {D : Gens m → Diff K}

def extract (D : Gens m → Diff K) (x : K) (p : Side m) (q : Pair m) (r : Side m) :=
  D (.inl p) (D (.inr (.inl q)) (D (.inr (.inr r)) x))

theorem select_one (hd : ∀ p q, D p (factor A q) = if q = p then factor A q else 0)
    (i : Fin (m+1)) (j k : Fin m) (p : Side m) (q : Pair m) (r : Side m) :
    extract D (tri A i j k) p q r =
      if (i,j) = p ∧ (j,k) = q ∧ (i,k) = r then tri A i j k else 0 := by
  unfold extract
  have hc : D (.inr (.inr r)) (tri A i j k) =
      if (i,k) = r then tri A i j k else 0 := by
    simp [tri,Derivation.leibniz,hd,smul_eq_mul]
  have hb : D (.inr (.inl q)) (tri A i j k) =
      if (j,k) = q then tri A i j k else 0 := by
    simp [tri,Derivation.leibniz,hd,smul_eq_mul]
    split <;> ring
  have ha : D (.inl p) (tri A i j k) =
      if (i,j) = p then tri A i j k else 0 := by
    simp [tri,Derivation.leibniz,hd,smul_eq_mul]
    split <;> ring
  by_cases hc' : (i,k) = r
  · rw [hc,if_pos hc']
    by_cases hb' : (j,k) = q
    · rw [hb,if_pos hb',ha]
      simp [hc',hb']
    · rw [hb,if_neg hb',map_zero]
      simp [hb']
  · rw [hc,if_neg hc',map_zero,map_zero]
    simp [hc']

theorem select_trace (hd : ∀ p q, D p (factor A q) = if q = p then factor A q else 0)
    (p : Side m) (q : Pair m) (r : Side m) :
    extract D (A.val H) p q r =
      algebraMap ℝ K (rectangularCoefficients p q r) *
        (factor A (.inl p) * factor A (.inr (.inl q)) * factor A (.inr (.inr r))) := by
  rw [chart_trace]
  unfold extract
  simp only [map_sum]
  change (∑ i, ∑ j, ∑ k, extract D (tri A i j k) p q r) = _
  rw [Finset.sum_eq_single_of_mem p.1 (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem p.2 (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem q.2 (Finset.mem_univ _)]
      · rw [select_one hd]
        simp only [Prod.ext_iff,Prod.mk.eta,rectangularCoefficients]
        by_cases h : p.1 = r.1 ∧ p.2 = q.1 ∧ q.2 = r.2
        · obtain ⟨hp,hq,hr⟩ := h
          have hq' : (p.2,q.2) = q := Prod.ext hq rfl
          have hr' : (p.1,q.2) = r := Prod.ext hp hr
          simp only [tri,hq',hr',Prod.mk.eta]
          simp [hp,hq,hr]
        · have e : ¬(p.2 = q.1 ∧ p.1 = r.1 ∧ q.2 = r.2) := by tauto
          simp [h,e]
      · intro k _ hk
        simp [select_one hd,Prod.ext_iff,hk]
    · intro j _ hj
      simp [select_one hd,Prod.ext_iff,hj]
  · intro i _ hi
    simp [select_one hd,Prod.ext_iff,hi]

end MatrixComplexity.TensorAttention
