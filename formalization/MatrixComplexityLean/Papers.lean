import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Probability.Distributions.Geometric
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section

namespace MatrixComplexity

namespace ExactPolynomialAttention

def dotProduct {n : Nat} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

def quadraticFeature {n : Nat} (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  x i * x j

def quadraticFeatureInner {n : Nat} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    quadraticFeature x i j * quadraticFeature y i j

/-- The quadratic Taylor kernel has an exact degree-two tensor feature map. -/
theorem quadratic_kernel_feature_identity {n : Nat} (x y : Fin n → ℝ) :
    dotProduct x y ^ 2 = quadraticFeatureInner x y := by
  classical
  unfold dotProduct quadraticFeatureInner quadraticFeature
  calc
    (∑ i : Fin n, x i * y i) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (x i * y i) * (x j * y j) := by
          rw [pow_two, Fintype.sum_mul_sum]
    _ = ∑ i : Fin n, ∑ j : Fin n, (x i * x j) * (y i * y j) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          ring

end ExactPolynomialAttention

namespace TensorAttention

/-- Reordering a finite three-way tensor contraction preserves its value. -/
theorem tensor_contraction_reorder {n : Nat}
    (T : Fin n → Fin n → Fin n → ℝ)
    (a b c : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      ((a i * b j) * c k) * T i j k) =
    (∑ i : Fin n, a i * (∑ j : Fin n, b j *
      (∑ k : Fin n, c k * T i j k))) := by
  classical
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

end TensorAttention

namespace AttentionPrecision

def softmaxWeight {n : Nat} (scores : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.exp (scores i) / ∑ j : Fin n, Real.exp (scores j)

/-- Adding one common offset to every score leaves every softmax weight fixed. -/
theorem softmaxWeight_add_const {n : Nat} (scores : Fin n → ℝ)
    (i : Fin n) (c : ℝ) :
    softmaxWeight (fun j => scores j + c) i = softmaxWeight scores i := by
  classical
  unfold softmaxWeight
  have hden : (∑ j : Fin n, Real.exp (scores j)) ≠ 0 := by
    apply ne_of_gt
    apply Finset.sum_pos
    · intro j hj
      exact Real.exp_pos _
    · exact ⟨i, Finset.mem_univ i⟩
  simp_rw [Real.exp_add]
  rw [← Finset.sum_mul]
  field_simp [hden, Real.exp_ne_zero c]

end AttentionPrecision

namespace PreprocessedAttention

def normalizeWeights {n : Nat} (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  w i / (Finset.univ : Finset (Fin n)).sum w

def normalizedValue {n : Nat} (w v : Fin n → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n)).sum (fun i => normalizeWeights w i * v i)

theorem normalizedWeights_sum_one {n : Nat} (w : Fin n → ℝ)
    (hden : (∑ j : Fin n, w j) ≠ 0) :
    (Finset.univ : Finset (Fin n)).sum (fun i => normalizeWeights w i) = 1 := by
  unfold normalizeWeights
  calc
    (Finset.univ : Finset (Fin n)).sum (fun i =>
        w i / (Finset.univ : Finset (Fin n)).sum w) =
      ((Finset.univ : Finset (Fin n)).sum w) /
        ((Finset.univ : Finset (Fin n)).sum w) := (Finset.sum_div _ _ _).symm
    _ = 1 := div_self hden

/-- A normalized weighted readout preserves a constant value vector. -/
theorem normalizedValue_const {n : Nat} (w v : Fin n → ℝ) (c : ℝ)
    (hden : (∑ j : Fin n, w j) ≠ 0)
    (hv : ∀ i, v i = c) :
    normalizedValue w v = c := by
  unfold normalizedValue
  calc
    (Finset.univ : Finset (Fin n)).sum (fun i => normalizeWeights w i * v i) =
        (Finset.univ : Finset (Fin n)).sum (fun i => normalizeWeights w i * c) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hv i]
    _ = (Finset.univ : Finset (Fin n)).sum (fun i => normalizeWeights w i) * c := by
      exact (Finset.sum_mul _ _ _).symm
    _ = c := by
      rw [normalizedWeights_sum_one w hden, one_mul]

end PreprocessedAttention

namespace TransformerCacheUpdates

def causalReadout {n : Nat} (scores values : Fin n → ℝ) (t : Fin n) : ℝ :=
  (∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => k ≤ t),
    Real.exp (scores k) * values k) /
  (∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => k ≤ t),
    Real.exp (scores k))

/-- A causal attention readout at `t` only depends on coordinates through `t`. -/
theorem causalReadout_prefix_invariant {n : Nat}
    (scores₁ scores₂ values₁ values₂ : Fin n → ℝ) (t : Fin n)
    (hs : ∀ k, k ≤ t → scores₁ k = scores₂ k)
    (hv : ∀ k, k ≤ t → values₁ k = values₂ k) :
    causalReadout scores₁ values₁ t = causalReadout scores₂ values₂ t := by
  unfold causalReadout
  have hnum :
      (∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => k ≤ t),
        Real.exp (scores₁ k) * values₁ k) =
      (∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => k ≤ t),
        Real.exp (scores₂ k) * values₂ k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkt : k ≤ t := (Finset.mem_filter.mp hk).2
    rw [hs k hkt, hv k hkt]
  have hden :
      (∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => k ≤ t),
        Real.exp (scores₁ k)) =
      (∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => k ≤ t),
        Real.exp (scores₂ k)) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact congrArg Real.exp (hs k ((Finset.mem_filter.mp hk).2))
  rw [hnum, hden]

end TransformerCacheUpdates

namespace MemoryRecomputationAttention

/-- A linear memory map into fewer scalar coordinates must lose a nonzero
direction. -/
theorem linear_storage_has_kernel {n m : Nat}
    (f : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hmn : m < n) :
    ∃ x, x ≠ 0 ∧ f x = 0 := by
  classical
  by_contra h
  have hf : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hzero : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    exact h ⟨x - y, hdiff, hzero⟩
  have hdim := LinearMap.finrank_le_finrank_of_injective hf
  have hnm : n ≤ m := by simpa only [Module.finrank_fin_fun] using hdim
  exact not_lt_of_ge hnm hmn

end MemoryRecomputationAttention

namespace AttentionIO

def leftProjection {m n p : Nat}
    (S : Finset ((Fin m × Fin n) × Fin p)) : Finset (Fin m × Fin n) :=
  S.image Prod.fst

def rightProjection {m n p : Nat}
    (S : Finset ((Fin m × Fin n) × Fin p)) : Finset (Fin n × Fin p) :=
  S.image (fun t => (t.1.2, t.2))

def phaseEncoding {m n p : Nat}
    (t : (Fin m × Fin n) × Fin p) :
    (Fin m × Fin n) × (Fin n × Fin p) :=
  (t.1, (t.1.2, t.2))

/-- Scalar products in a phase inject into pairs of left and right matrix
entries. -/
theorem phase_projection_card_bound {m n p : Nat}
    (S : Finset ((Fin m × Fin n) × Fin p)) :
    S.card ≤ (leftProjection S).card * (rightProjection S).card := by
  classical
  let L := leftProjection S
  let R := rightProjection S
  have hmap : Set.MapsTo phaseEncoding
      (S : Set ((Fin m × Fin n) × Fin p))
      ((L ×ˢ R : Finset ((Fin m × Fin n) × (Fin n × Fin p))) : Set _) := by
    intro t ht
    change phaseEncoding t ∈ (L ×ˢ R : Finset ((Fin m × Fin n) × (Fin n × Fin p)))
    apply Finset.mem_product.mpr
    constructor
    · change t.1 ∈ S.image Prod.fst
      exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
    · change (t.1.2, t.2) ∈ S.image (fun x => (x.1.2, x.2))
      exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
  have hinj : Set.InjOn phaseEncoding (S : Set ((Fin m × Fin n) × Fin p)) := by
    intro x hx y hy hxy
    rcases x with ⟨⟨i, k⟩, j⟩
    rcases y with ⟨⟨i', k'⟩, j'⟩
    simp [phaseEncoding] at hxy
    rcases hxy with ⟨hleft, hright⟩
    rcases hleft with ⟨rfl, rfl⟩
    rcases hright with ⟨_, rfl⟩
    rfl
  calc
    S.card ≤ (L ×ˢ R).card := Finset.card_le_card_of_injOn
      phaseEncoding hmap hinj
    _ = L.card * R.card := Finset.card_product _ _
    _ = (leftProjection S).card * (rightProjection S).card := rfl

/-- The scalar products assigned to one memory phase. -/
def phaseProducts {m n p T : Nat}
    (phaseOf : ((Fin m × Fin n) × Fin p) → Fin T) (t : Fin T) :
    Finset ((Fin m × Fin n) × Fin p) :=
  Finset.univ.filter (fun x => phaseOf x = t)

/-- If every phase can access at most `S` entries from each input matrix, then
covering all `m*n*p` scalar products requires `m*n*p ≤ T*S²` phases capacity.
This is the finite phase-counting form of the matrix-multiplication I/O lower
bound. -/
theorem phase_count_lower_bound {m n p T S : Nat}
    (phaseOf : ((Fin m × Fin n) × Fin p) → Fin T)
    (hleft : ∀ t, (leftProjection (phaseProducts phaseOf t)).card ≤ S)
    (hright : ∀ t, (rightProjection (phaseProducts phaseOf t)).card ≤ S) :
    m * n * p ≤ T * (S * S) := by
  classical
  have hpartition : Fintype.card ((Fin m × Fin n) × Fin p) =
      ∑ t : Fin T, (phaseProducts phaseOf t).card := by
    simpa [phaseProducts] using
      (Finset.card_eq_sum_card_fiberwise (f := phaseOf)
        (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _))
  calc
    m * n * p = Fintype.card ((Fin m × Fin n) × Fin p) := by simp [Nat.mul_assoc]
    _ = ∑ t : Fin T, (phaseProducts phaseOf t).card := hpartition
    _ ≤ ∑ t : Fin T, S * S := Finset.sum_le_sum fun t _ => by
      calc
        (phaseProducts phaseOf t).card ≤
            (leftProjection (phaseProducts phaseOf t)).card *
              (rightProjection (phaseProducts phaseOf t)).card :=
          phase_projection_card_bound (phaseProducts phaseOf t)
        _ ≤ S * S := Nat.mul_le_mul (hleft t) (hright t)
    _ = T * (S * S) := by simp

end AttentionIO

namespace BatchedTop1

abbrev BlockVector (n : Nat) := (Fin n → ℝ) × (Fin n → ℝ)

def dot {n : Nat} (x y : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, x k * y k

def blockDot {n : Nat} (x y : BlockVector n) : ℝ :=
  dot x.1 y.1 + dot x.2 y.2

def matMul {m n p : Nat}
    (A : Fin m → Fin n → ℝ) (B : Fin n → Fin p → ℝ) : Fin m → Fin p → ℝ :=
  fun i j => ∑ k : Fin n, A i k * B k j

def queryVector {m n : Nat}
    (A Z : Fin m → Fin n → ℝ) (i : Fin m) : BlockVector n :=
  (fun k => A i k, fun k => Z i k)

def negativeUnit {n : Nat} (j : Fin n) : Fin n → ℝ :=
  fun k => if k = j then -1 else 0

def candidates {n : Nat} (B : Fin n → Fin n → ℝ) : Fin (n + 1) → BlockVector n :=
  Fin.cases (0, 0) (fun j => (fun k => B k j, negativeUnit j))

def queryScores {m n : Nat}
    (A : Fin m → Fin n → ℝ) (B : Fin n → Fin n → ℝ)
    (Z : Fin m → Fin n → ℝ) (i : Fin m) : Fin (n + 1) → ℝ :=
  fun c => blockDot (queryVector A Z i) (candidates B c)

def IsFirstMax {N : Nat} (scores : Fin N → ℝ) (winner : Fin N) : Prop :=
  ∀ c, scores c ≤ scores winner ∧ (scores c = scores winner → winner ≤ c)

theorem dot_negativeUnit {n : Nat} (x : Fin n → ℝ) (j : Fin n) :
    dot x (negativeUnit j) = -x j := by
  classical
  unfold dot negativeUnit
  rw [Finset.sum_eq_single j]
  · simp
  · intro k hk hkj
    simp [hkj]
  · simp

theorem isFirstMax_zero_iff {n : Nat} (scores : Fin (n + 1) → ℝ) :
    IsFirstMax scores 0 ↔ ∀ c, scores c ≤ scores 0 := by
  constructor
  · intro h c
    exact (h c).1
  · intro h c
    refine ⟨h c, ?_⟩
    intro _
    change 0 ≤ c.val
    exact Nat.zero_le _

theorem anchor_score_zero {m n : Nat}
    (A : Fin m → Fin n → ℝ) (B : Fin n → Fin n → ℝ)
    (Z : Fin m → Fin n → ℝ) (i : Fin m) :
    queryScores A B Z i 0 = 0 := by
  simp [queryScores, candidates, queryVector, blockDot, dot]

theorem challenger_score {m n : Nat}
    (A : Fin m → Fin n → ℝ) (B : Fin n → Fin n → ℝ)
    (Z : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) :
    queryScores A B Z i j.succ = matMul A B i j - Z i j := by
  rw [show queryScores A B Z i j.succ =
      dot (fun k => A i k) (fun k => B k j) +
        dot (fun k => Z i k) (negativeUnit j) by rfl]
  rw [dot_negativeUnit]
  rfl

theorem anchor_wins_iff_row_orthant {m n : Nat}
    (A : Fin m → Fin n → ℝ) (B : Fin n → Fin n → ℝ)
    (Z : Fin m → Fin n → ℝ) (i : Fin m) :
    IsFirstMax (queryScores A B Z i) 0 ↔
      ∀ j, matMul A B i j ≤ Z i j := by
  rw [isFirstMax_zero_iff]
  constructor
  · intro h j
    have hj : matMul A B i j - Z i j ≤ 0 := by
      simpa only [challenger_score, anchor_score_zero] using h j.succ
    exact sub_nonpos.mp hj
  · intro h c
    refine Fin.cases ?_ ?_ c
    · exact le_rfl
    · intro j
      rw [challenger_score, anchor_score_zero]
      exact sub_nonpos.mpr (h j)

theorem batched_orthant_reduction {m n : Nat}
    (A : Fin m → Fin n → ℝ) (B : Fin n → Fin n → ℝ)
    (Z : Fin m → Fin n → ℝ) :
    (∀ i, IsFirstMax (queryScores A B Z i) 0) ↔
      ∀ i j, matMul A B i j ≤ Z i j := by
  constructor
  · intro h i j
    exact (anchor_wins_iff_row_orthant A B Z i).mp (h i) j
  · intro h i
    exact (anchor_wins_iff_row_orthant A B Z i).mpr (fun j => h i j)

end BatchedTop1

namespace SoftmaxSampling

def MinEntropyPromise {n : Nat} (p : Fin n → ℝ) (α V : ℝ) : Prop :=
  ∀ i, 0 ≤ p i ∧ (0 < p i → α * Real.log V ≤ -Real.log (p i))

/-- The min-entropy promise bounds each atom by `exp(-α log V)`. -/
theorem minEntropy_atom_bound {n : Nat} (p : Fin n → ℝ) (α V : ℝ)
    (hmin : MinEntropyPromise p α V) :
    ∀ i, p i ≤ Real.exp (-α * Real.log V) := by
  intro i
  rcases hmin i with ⟨hnonneg, hentropy⟩
  by_cases hz : p i = 0
  · rw [hz]
    exact le_of_lt (Real.exp_pos _)
  · have hp : 0 < p i := lt_of_le_of_ne hnonneg (Ne.symm hz)
    have hlog : Real.log (p i) ≤ -α * Real.log V := by
      have h := neg_le_neg (hentropy hp)
      simpa only [neg_neg, neg_mul] using h
    have hexp : Real.exp (Real.log (p i)) ≤ Real.exp (-α * Real.log V) :=
      Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log hp] at hexp

/-- The one-trial joint mass of proposing token `i` uniformly and accepting it
with probability `p i / cap`. -/
def rejectionAcceptedMass {n : Nat} (p : Fin n → ℝ) (cap : ℝ) (i : Fin n) : ℝ :=
  p i / ((n : ℝ) * cap)

/-- Total probability that one uniform rejection-sampling proposal is accepted. -/
def rejectionSuccessMass {n : Nat} (p : Fin n → ℝ) (cap : ℝ) : ℝ :=
  ∑ i : Fin n, rejectionAcceptedMass p cap i

theorem rejectionSuccessMass_eq_one_div {n : Nat} (p : Fin n → ℝ) (cap : ℝ)
    (hsum : (∑ i : Fin n, p i) = 1) :
    rejectionSuccessMass p cap = 1 / ((n : ℝ) * cap) := by
  unfold rejectionSuccessMass rejectionAcceptedMass
  calc
    (∑ i : Fin n, p i / ((n : ℝ) * cap)) =
        (∑ i : Fin n, p i) / ((n : ℝ) * cap) := (Finset.sum_div _ _ _).symm
    _ = 1 / ((n : ℝ) * cap) := by rw [hsum]

/-- Conditioning on acceptance gives exactly the target probability vector. -/
theorem rejectionConditionalLaw {n : Nat} (p : Fin n → ℝ) (cap : ℝ)
    (hcap : 0 < cap) (hn : 0 < n)
    (hsum : (∑ i : Fin n, p i) = 1) :
    ∀ i, rejectionAcceptedMass p cap i / rejectionSuccessMass p cap = p i := by
  have hden : (n : ℝ) * cap ≠ 0 :=
    ne_of_gt (mul_pos (Nat.cast_pos.mpr hn) hcap)
  rw [rejectionSuccessMass_eq_one_div p cap hsum]
  intro i
  unfold rejectionAcceptedMass
  field_simp [hden]

/-- The cap condition makes every rejection-sampling acceptance probability
valid, since it lies in `[0,1]`. -/
theorem rejectionAcceptanceProbability_le_one {n : Nat} (p : Fin n → ℝ)
    (cap : ℝ) (hcap : 0 < cap) (hupper : ∀ i, p i ≤ cap) :
    ∀ i, p i / cap ≤ 1 := by
  intro i
  calc
    p i / cap ≤ cap / cap :=
      div_le_div_of_nonneg_right (hupper i) (le_of_lt hcap)
    _ = 1 := div_self (ne_of_gt hcap)

/-- The min-entropy atom bound is the usual inverse-power cap. -/
theorem minEntropy_atom_bound_rpow {n : Nat} (p : Fin n → ℝ) (α V : ℝ)
    (hV : 0 < V) (hmin : MinEntropyPromise p α V) :
    ∀ i, p i ≤ V ^ (-α) := by
  intro i
  calc
    p i ≤ Real.exp (-α * Real.log V) := minEntropy_atom_bound p α V hmin i
    _ = Real.exp (Real.log V * -α) := by congr 1; ring
    _ = V ^ (-α) := by rw [Real.rpow_def_of_pos hV]

/-- The min-entropy cap gives valid acceptance probabilities for every token. -/
theorem minEntropy_rejectionAcceptanceProbability_le_one {n : Nat}
    (p : Fin n → ℝ) (α V : ℝ) (hV : 0 < V)
    (hmin : MinEntropyPromise p α V) :
    ∀ i, p i / V ^ (-α) ≤ 1 := by
  exact rejectionAcceptanceProbability_le_one p (V ^ (-α))
    (Real.rpow_pos_of_pos hV _)
    (minEntropy_atom_bound_rpow p α V hV hmin)

/-- With inverse-power cap `V^(-α)`, the reciprocal success-mass scale is
`V^(1-α)`, the exponent appearing in the sampling upper bound. -/
theorem rejectionTrialScale_eq_rpow {α V : ℝ} (hV : 0 < V) :
    V * V ^ (-α) = V ^ (1 - α) := by
  calc
    V * V ^ (-α) = V ^ (1 : ℝ) * V ^ (-α) := by simp
    _ = V ^ ((1 : ℝ) + (-α)) := (Real.rpow_add hV _ _).symm
    _ = V ^ (1 - α) := by congr 1

/-- If independent trials have success probability `p`, Mathlib's geometric measure
counts failures before the first success, so the expected number of trials is `1 / p`. -/
theorem geometricExpectedTrials_eq_inverse_probability (p : unitInterval) (hp : p ≠ 0) :
    ∫ k : ℕ, ((k + 1 : ℕ) : ℝ) ∂ProbabilityTheory.geometricMeasure p =
      (p : ℝ)⁻¹ := by
  rw [ProbabilityTheory.integral_geometricMeasure hp]
  have hpReal : (p : ℝ) ≠ 0 := by
    intro h
    apply hp
    exact Subtype.ext h
  have hpPos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (Ne.symm hpReal)
  have hratio : ‖1 - (p : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.2.2)]
    linarith
  have hseries :
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ k = 1 / (p : ℝ) ^ 2 := by
    simpa [Nat.choose_one_right] using
      (tsum_choose_mul_geometric_of_norm_lt_one (k := 1) (r := 1 - (p : ℝ)) hratio)
  calc
    ∑' k : ℕ, ((1 - (p : ℝ)) ^ k * (p : ℝ)) • ((k + 1 : ℕ) : ℝ) =
        (p : ℝ) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ^ k := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      simp only [smul_eq_mul]
      ring
    _ = (p : ℝ) * (1 / (p : ℝ) ^ 2) := by rw [hseries]
    _ = (p : ℝ)⁻¹ := by field_simp [hpReal]

/-- In uniform rejection sampling, each trial succeeds with mass `1 / (n * cap)`.
Repeated independent trials therefore need `n * cap` proposals in expectation. -/
theorem rejectionSampling_expectedTrials_eq_n_mul_cap {n : Nat}
    (p : Fin n → ℝ) (cap : ℝ) (hn : 0 < n) (hcap : 0 < cap)
    (hprob : ∀ i, 0 ≤ p i) (hupper : ∀ i, p i ≤ cap)
    (hsum : (∑ i : Fin n, p i) = 1) :
    ∃ q : unitInterval,
      (q : ℝ) = rejectionSuccessMass p cap ∧
      ∫ k : ℕ, ((k + 1 : ℕ) : ℝ) ∂ProbabilityTheory.geometricMeasure q =
        (n : ℝ) * cap := by
  have hden : 0 < (n : ℝ) * cap := mul_pos (Nat.cast_pos.mpr hn) hcap
  have hacceptanceValid : ∀ i, 0 ≤ p i / cap ∧ p i / cap ≤ 1 := by
    intro i
    exact ⟨div_nonneg (hprob i) (le_of_lt hcap),
      rejectionAcceptanceProbability_le_one p cap hcap hupper i⟩
  have hupper' : ∀ i, p i ≤ cap := by
    intro i
    have hi := (div_le_iff₀ hcap).mp (hacceptanceValid i).2
    simpa using hi
  have hsumcap : (1 : ℝ) ≤ (n : ℝ) * cap := by
    calc
      1 = ∑ i : Fin n, p i := hsum.symm
      _ ≤ ∑ i : Fin n, cap := Finset.sum_le_sum (fun i _ => hupper' i)
      _ = (n : ℝ) * cap := by simp
  have hsuccess := rejectionSuccessMass_eq_one_div p cap hsum
  have hsuccess_pos : 0 < rejectionSuccessMass p cap := by
    rw [hsuccess]
    exact div_pos one_pos hden
  have hsuccess_le : rejectionSuccessMass p cap ≤ 1 := by
    rw [hsuccess, div_le_iff₀ hden]
    nlinarith
  let q : unitInterval :=
    ⟨rejectionSuccessMass p cap, hsuccess_pos.le, hsuccess_le⟩
  have hqval : (q : ℝ) = 1 / ((n : ℝ) * cap) := by
    dsimp [q]
    exact hsuccess
  have hqne : q ≠ 0 := by
    intro h
    have hv : (q : ℝ) = 0 := congrArg Subtype.val h
    rw [hqval] at hv
    have : 0 < 1 / ((n : ℝ) * cap) := div_pos one_pos hden
    linarith
  refine ⟨q, rfl, ?_⟩
  calc
    ∫ k : ℕ, ((k + 1 : ℕ) : ℝ)
        ∂ProbabilityTheory.geometricMeasure q = (q : ℝ)⁻¹ :=
      geometricExpectedTrials_eq_inverse_probability q hqne
    _ = (n : ℝ) * cap := by
      rw [hqval]
      field_simp [ne_of_gt hden]

/-- Under the min-entropy promise on an alphabet of size `n`, the expected
number of uniform rejection proposals is `n^(1 - α)`. -/
theorem minEntropy_expectedTrials_eq_rpow {n : Nat} (p : Fin n → ℝ) (α : ℝ)
    (hn : 0 < n) (hmin : MinEntropyPromise p α (n : ℝ))
    (hsum : (∑ i : Fin n, p i) = 1) :
    ∃ q : unitInterval,
      (q : ℝ) = rejectionSuccessMass p ((n : ℝ) ^ (-α)) ∧
      ∫ k : ℕ, ((k + 1 : ℕ) : ℝ) ∂ProbabilityTheory.geometricMeasure q =
        (n : ℝ) ^ (1 - α) := by
  have hnReal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcap : 0 < (n : ℝ) ^ (-α) := Real.rpow_pos_of_pos hnReal _
  have hexpected := rejectionSampling_expectedTrials_eq_n_mul_cap
    p ((n : ℝ) ^ (-α)) hn hcap (fun i => (hmin i).1)
    (minEntropy_atom_bound_rpow p α (n : ℝ) hnReal hmin) hsum
  rcases hexpected with ⟨q, hq, hcount⟩
  refine ⟨q, hq, ?_⟩
  calc
    ∫ k : ℕ, ((k + 1 : ℕ) : ℝ)
        ∂ProbabilityTheory.geometricMeasure q = (n : ℝ) * (n : ℝ) ^ (-α) := hcount
    _ = (n : ℝ) ^ (1 - α) := rejectionTrialScale_eq_rpow hnReal

end SoftmaxSampling

namespace RidgePrediction

def ridgeCoefficient {n : Nat} (x y : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i * y i) / (1 + ∑ i : Fin n, x i * x i)

/-- The one-feature ridge coefficient solves the regularized normal equation. -/
theorem ridgeCoefficient_solves_normal_equation {n : Nat}
    (x y : Fin n → ℝ) :
    (1 + ∑ i : Fin n, x i * x i) * ridgeCoefficient x y =
      ∑ i : Fin n, x i * y i := by
  classical
  have hnonneg : 0 ≤ ∑ i : Fin n, x i * x i := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_self_nonneg (x i)
  have hden : (1 + ∑ i : Fin n, x i * x i) ≠ 0 := by linarith
  unfold ridgeCoefficient
  rw [div_eq_mul_inv]
  calc
    (1 + ∑ i : Fin n, x i * x i) *
        ((∑ i : Fin n, x i * y i) * (1 + ∑ i : Fin n, x i * x i)⁻¹) =
      (∑ i : Fin n, x i * y i) *
        ((1 + ∑ i : Fin n, x i * x i) * (1 + ∑ i : Fin n, x i * x i)⁻¹) := by ring
    _ = ∑ i : Fin n, x i * y i := by
      simp [mul_inv_cancel₀ hden]

end RidgePrediction

namespace MatrixProductVerification

def matVec {m n : Nat} (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i => ∑ j : Fin n, A i j * x j

def basisVector {n : Nat} (j : Fin n) : Fin n → ℝ :=
  fun k => if k = j then 1 else 0

theorem matVec_basisVector {m n : Nat}
    (A : Fin m → Fin n → ℝ) (j : Fin n) (i : Fin m) :
    matVec A (basisVector j) i = A i j := by
  classical
  unfold matVec basisVector
  rw [Finset.sum_eq_single j]
  · simp
  · intro k hk hkj
    simp [hkj]
  · simp

/-- Equality of two matrices is equivalent to agreement on every basis vector. -/
theorem matrixProduct_eq_iff_basis_checks {m n p : Nat}
    (A : Fin m → Fin n → ℝ) (B : Fin n → Fin p → ℝ)
    (C : Fin m → Fin p → ℝ) :
    (∀ i j, BatchedTop1.matMul A B i j = C i j) ↔
      (∀ j i, matVec (BatchedTop1.matMul A B) (basisVector j) i =
        matVec C (basisVector j) i) := by
  constructor
  · intro h j i
    rw [matVec_basisVector, matVec_basisVector]
    exact h i j
  · intro h i j
    have hij := h j i
    simpa only [matVec_basisVector] using hij

end MatrixProductVerification

namespace DeltaRule

def mixedDifference (f : ℝ → ℝ → ℝ) : ℝ :=
  f 1 1 - f 1 0 - f 0 1 + f 0 0

/-- The four-corner mixed difference extracts the coefficient of `x*y` from
an affine-bilinear expression. -/
theorem mixedDifference_bilinear (a b c d : ℝ) :
    mixedDifference (fun x y => a * x * y + b * x + c * y + d) = a := by
  unfold mixedDifference
  ring

end DeltaRule

namespace PerExampleGradientClipping

def clipVector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : ℝ) (x : E) : E :=
  if ‖x‖ ≤ C then x else (C / ‖x‖) • x

/-- Norm clipping never returns a vector longer than its threshold. -/
theorem norm_clipVector_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : ℝ) (x : E) (hC : 0 ≤ C) : ‖clipVector C x‖ ≤ C := by
  by_cases h : ‖x‖ ≤ C
  · simp [clipVector, h]
  · have hgt : C < ‖x‖ := lt_of_not_ge h
    have hx : ‖x‖ ≠ 0 := ne_of_gt (lt_of_le_of_lt hC hgt)
    have hscale : 0 ≤ C / ‖x‖ := div_nonneg hC (norm_nonneg x)
    rw [clipVector, ite_eq_right h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale]
    have hmul : C / ‖x‖ * ‖x‖ = C := by
      field_simp [hx]
    rw [hmul]

end PerExampleGradientClipping

end MatrixComplexity
