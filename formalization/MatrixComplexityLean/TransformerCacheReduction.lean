import MatrixComplexityLean.Papers
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A scalar edit encodes matrix products in a causal value cache

The construction has one edited token, a block of data tokens, and
a block of query tokens. The first layer creates row-dependent
multiples of the edit, and the second layer applies the resulting
normalized exponential matrix to fixed data. The third value
projection is the identity.
-/

namespace MatrixComplexity.TransformerCacheUpdates

open scoped Matrix BigOperators

noncomputable section

section CausalModel

variable {T F : Type*} [Fintype T] [Fintype F] [DecidableEq F]

def maskedWeight (time : T → ℕ) (scores : Matrix T T ℝ) (i j : T) : ℝ :=
  if time j ≤ time i then Real.exp (scores i j) else 0

def causalWeightMatrix (time : T → ℕ) (scores : Matrix T T ℝ) : Matrix T T ℝ :=
  Matrix.of fun i j => maskedWeight time scores i j / ∑ u, maskedWeight time scores i u

theorem causalWeightMatrix_denominator_pos (time : T → ℕ) (scores : Matrix T T ℝ) (i : T) :
    0 < ∑ u, maskedWeight time scores i u := by
  classical
  have hpos : 0 < maskedWeight time scores i i := by
    simpa only [maskedWeight, le_refl, if_pos] using Real.exp_pos (scores i i)
  exact hpos.trans_le (Finset.single_le_sum
    (fun u _ => by unfold maskedWeight; split <;> positivity) (Finset.mem_univ i))

/-- Query weights absorb the model's fixed reciprocal square root
of the positive width. All four projection matrices are square. -/
structure CacheLayer (F : Type*) where
  query : Matrix F F ℝ
  key : Matrix F F ℝ
  value : Matrix F F ℝ
  output : Matrix F F ℝ

def CacheLayer.scores (layer : CacheLayer F) (H : Matrix T F ℝ) : Matrix T T ℝ :=
  (H * layer.query) * (H * layer.key)ᵀ

def CacheLayer.hidden (layer : CacheLayer F) (time : T → ℕ) (H : Matrix T F ℝ) : Matrix T F ℝ :=
  H + causalWeightMatrix time (layer.scores H) * (H * layer.value) * layer.output

def CacheLayer.cache (layer : CacheLayer F) (H : Matrix T F ℝ) : Matrix T F ℝ × Matrix T F ℝ :=
  (H * layer.key, H * layer.value)

/-- Multiplying the query weights by sqrt(width) implements exactly
the same logits in the paper's scaled dot-product model. -/
theorem scaled_query_recovers_scores [Nonempty F] (layer : CacheLayer F) (H : Matrix T F ℝ) (i j : T) :
    ((H * (Real.sqrt (Fintype.card F : ℝ) • layer.query)) * (H * layer.key)ᵀ) i j /
        Real.sqrt (Fintype.card F : ℝ) = layer.scores H i j := by
  have h : Real.sqrt (Fintype.card F : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, CacheLayer.scores]
  field_simp [h] <;> ring

/-- A single nonzero weight copies one coordinate to one channel. -/
def routeChannel (source channel : F) : Matrix F F ℝ :=
  Matrix.of fun i j => if i = source ∧ j = channel then 1 else 0

theorem mul_routeChannel (H : Matrix T F ℝ) (source channel : F) (i : T) (j : F) :
    (H * routeChannel source channel) i j = if j = channel then H i source else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single source]
  · by_cases h : j = channel <;> simp [routeChannel, h]
  · intro k _ hk
    simp [routeChannel, hk]
  · simp

theorem routed_scores (H : Matrix T F ℝ) (q k channel : F) (i j : T) :
    ((H * routeChannel q channel) * (H * routeChannel k channel)ᵀ) i j = H i q * H j k := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, mul_routeChannel]
  rw [Finset.sum_eq_single channel]
  · simp
  · intro u _ hu
    simp [hu]
  · simp

end CausalModel

section HardInstance

abbrev HardToken (m n extraRows : ℕ) := Unit ⊕ (Fin m ⊕ (Fin n ⊕ Fin extraRows))
abbrev HardFeature (p extraCols : ℕ) := Fin 4 ⊕ (Fin p ⊕ Fin extraCols)

def editedToken {m n extraRows : ℕ} : HardToken m n extraRows := Sum.inl ()
def dataToken {m n extraRows : ℕ} (j : Fin m) : HardToken m n extraRows := Sum.inr (Sum.inl j)
def queryToken {m n extraRows : ℕ} (i : Fin n) : HardToken m n extraRows := Sum.inr (Sum.inr (Sum.inl i))
def unusedToken {m n extraRows : ℕ} (u : Fin extraRows) : HardToken m n extraRows :=
  Sum.inr (Sum.inr (Sum.inr u))

def editCoord {p extraCols : ℕ} : HardFeature p extraCols := Sum.inl 0
def flagCoord {p extraCols : ℕ} : HardFeature p extraCols := Sum.inl 1
def biasCoord {p extraCols : ℕ} : HardFeature p extraCols := Sum.inl 2
def keyCoord {p extraCols : ℕ} : HardFeature p extraCols := Sum.inl 3
def dataCoord {p extraCols : ℕ} (j : Fin p) : HardFeature p extraCols := Sum.inr (Sum.inl j)

def hardTime {m n extraRows : ℕ} : HardToken m n extraRows → ℕ
  | .inl _ => 0
  | .inr (.inl j) => 1 + j.val
  | .inr (.inr (.inl i)) => 1 + m + i.val
  | .inr (.inr (.inr u)) => 1 + m + n + u.val

private theorem time_edit_le {m n extraRows : ℕ} (i : Fin n) :
    hardTime (m := m) (n := n) (extraRows := extraRows) (editedToken (m := m) (n := n) (extraRows := extraRows)) ≤ hardTime (m := m) (n := n) (extraRows := extraRows) (queryToken i) := by
  simp [hardTime, editedToken]

private theorem time_data_le {m n extraRows : ℕ} (i : Fin n) (j : Fin m) :
    hardTime (m := m) (n := n) (extraRows := extraRows) (dataToken (extraRows := extraRows) (n := n) j) ≤ hardTime (m := m) (n := n) (extraRows := extraRows) (queryToken i) := by
  have h := j.isLt
  simp only [hardTime, dataToken, queryToken]
  omega

private theorem time_query_le {m n extraRows : ℕ} (i u : Fin n) :
    hardTime (m := m) (n := n) (extraRows := extraRows) (queryToken (m := m) (extraRows := extraRows) u) ≤ hardTime (m := m) (n := n) (extraRows := extraRows) (queryToken i) ↔ u ≤ i := by
  simp only [hardTime, queryToken, Fin.le_iff_val_le_val]
  omega

private theorem time_unused_gt {m n extraRows : ℕ} (i : Fin n) (u : Fin extraRows) :
    ¬hardTime (m := m) (n := n) (extraRows := extraRows) (unusedToken (m := m) (n := n) u) ≤ hardTime (m := m) (n := n) (extraRows := extraRows) (queryToken i) := by
  have h := i.isLt
  simp only [hardTime, unusedToken, queryToken]
  omega

private theorem sum_query_prefix {m n extraRows : ℕ} (i : Fin n) (f : HardToken m n extraRows → ℝ) :
    (∑ j, if hardTime j ≤ hardTime (m := m) (n := n) (extraRows := extraRows) (queryToken i) then f j else 0) =
      f editedToken + (∑ j : Fin m, f (dataToken j)) +
        ∑ j ∈ Finset.Iic i, f (queryToken j) := by
  simp_rw [Fintype.sum_sum_type]
  change (∑ j : Unit, if hardTime (m := m) (n := n) (extraRows := extraRows) (Sum.inl j) ≤ hardTime (m := m) (n := n) (extraRows := extraRows) (queryToken i) then f (Sum.inl j) else 0) +
    ((∑ j : Fin m, if hardTime (m := m) (n := n) (extraRows := extraRows) (dataToken j) ≤ hardTime (m := m) (n := n) (extraRows := extraRows) (queryToken i) then f (dataToken j) else 0) +
      ((∑ j : Fin n, if hardTime (m := m) (n := n) (extraRows := extraRows) (queryToken j) ≤ hardTime (m := m) (n := n) (extraRows := extraRows) (queryToken i) then f (queryToken j) else 0) +
       ∑ j : Fin extraRows, if hardTime (m := m) (n := n) (extraRows := extraRows) (unusedToken j) ≤ hardTime (m := m) (n := n) (extraRows := extraRows) (queryToken i) then f (unusedToken j) else 0)) = _
  have hI : (Finset.univ : Finset (Fin n)).filter (fun j => j ≤ i) = Finset.Iic i := by
    ext j
    simp
  have hu (u : Unit) : (if hardTime (m := m) (n := n) (extraRows := extraRows) (Sum.inl u : HardToken m n extraRows) ≤ hardTime (m := m) (n := n) (extraRows := extraRows) (queryToken i)
      then f (Sum.inl u) else 0) = f editedToken := by
    cases u
    simp [editedToken,hardTime]
  simp only [hu, Fintype.sum_unique, time_data_le, if_true, time_query_le, time_unused_gt, if_false,
    Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_filter, hI]
  ring

def hardInput {m n p extraRows extraCols : ℕ}
    (bias : Fin n → ℝ) (a : Fin m → ℝ) (B : Matrix (Fin m) (Fin p) ℝ) (t : ℝ) :
    Matrix (HardToken m n extraRows) (HardFeature p extraCols) ℝ :=
  Matrix.of fun row col =>
    match row, col with
    | .inl _, .inl c => if c = 0 then t else if c = 1 then 1 else 0
    | .inr (.inl j), .inl c => if c = 3 then a j else 0
    | .inr (.inl j), .inr (.inl k) => B j k
    | .inr (.inr (.inl i)), .inl c => if c = 2 then bias i else 0
    | _, _ => 0

def scalarEdit {m n p extraRows extraCols : ℕ} (t : ℝ) :
    Matrix (HardToken m n extraRows) (HardFeature p extraCols) ℝ :=
  Matrix.of fun row col => if row = editedToken ∧ col = editCoord then t else 0

theorem hardInput_single_edit {m n p extraRows extraCols : ℕ}
    (bias : Fin n → ℝ) (a : Fin m → ℝ) (B : Matrix (Fin m) (Fin p) ℝ) (t : ℝ) :
    hardInput (extraRows := extraRows) (extraCols := extraCols) bias a B 0 + scalarEdit t =
      hardInput bias a B t := by
  ext row col
  rcases row with u | (j | (i | e)) <;> rcases col with c | (j' | e') <;> try cases u
  all_goals try simp [hardInput, scalarEdit, editedToken, editCoord]
  all_goals split <;> simp_all [hardInput, scalarEdit, editedToken, editCoord]

def hardLayerOne (p extraCols : ℕ) : CacheLayer (HardFeature p extraCols) :=
  ⟨routeChannel biasCoord editCoord, routeChannel flagCoord editCoord, routeChannel editCoord editCoord, 1⟩

def dataProjection (p extraCols : ℕ) : Matrix (HardFeature p extraCols) (HardFeature p extraCols) ℝ :=
  Matrix.diagonal fun j => match j with
    | .inr (.inl _) => 1
    | _ => 0

def hardLayerTwo (p extraCols : ℕ) : CacheLayer (HardFeature p extraCols) :=
  ⟨routeChannel editCoord editCoord, routeChannel keyCoord editCoord, dataProjection p extraCols, 1⟩

def hardLayerThree (p extraCols : ℕ) : CacheLayer (HardFeature p extraCols) := ⟨0, 0, 1, 1⟩

theorem layerOne_scores {m n p extraRows extraCols : ℕ}
    (H : Matrix (HardToken m n extraRows) (HardFeature p extraCols) ℝ) (i j : HardToken m n extraRows) :
    (hardLayerOne p extraCols).scores H i j = H i biasCoord * H j flagCoord :=
  routed_scores H biasCoord flagCoord editCoord i j

theorem layerOne_hidden {m n p extraRows extraCols : ℕ}
    (H : Matrix (HardToken m n extraRows) (HardFeature p extraCols) ℝ)
    (i : HardToken m n extraRows) (f : HardFeature p extraCols) :
    (hardLayerOne p extraCols).hidden hardTime H i f =
      H i f + ∑ j, causalWeightMatrix hardTime ((hardLayerOne p extraCols).scores H) i j *
        (if f = editCoord then H j editCoord else 0) := by
  change (H + causalWeightMatrix hardTime ((hardLayerOne p extraCols).scores H) *
    (H * routeChannel (F := HardFeature p extraCols) editCoord editCoord) * (1 : Matrix (HardFeature p extraCols) (HardFeature p extraCols) ℝ)) i f = _
  rw [Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
  simp_rw [mul_routeChannel]

theorem layerOne_preserves_other {m n p extraRows extraCols : ℕ}
    (H : Matrix (HardToken m n extraRows) (HardFeature p extraCols) ℝ)
    (i : HardToken m n extraRows) (f : HardFeature p extraCols) (hf : f ≠ editCoord) :
    (hardLayerOne p extraCols).hidden hardTime H i f = H i f := by
  rw [layerOne_hidden]
  simp [hf]

def firstLayerBias {m n : ℕ} (scale : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.log (((m : ℝ) + i.val + 1) * scale i / (1 - scale i))

private theorem firstLayerBias_weight {m n : ℕ} (scale : Fin n → ℝ) (i : Fin n)
    (h₀ : 0 < scale i) (h₁ : scale i < 1) :
    Real.exp (firstLayerBias (m := m) scale i) /
      (Real.exp (firstLayerBias (m := m) scale i) + (m : ℝ) + i.val + 1) = scale i := by
  have hc : 0 < (m : ℝ) + i.val + 1 := by positivity
  have hl : 0 < 1 - scale i := sub_pos.mpr h₁
  have hv : 0 < ((m : ℝ) + i.val + 1) * scale i / (1 - scale i) := div_pos (mul_pos hc h₀) hl
  rw [firstLayerBias, Real.exp_log hv]
  have hn : ((m : ℝ) + i.val + 1) * scale i / (1 - scale i) + (m : ℝ) + i.val + 1 ≠ 0 := by positivity
  apply (div_eq_iff hn).mpr
  field_simp [hl.ne'] <;> ring

private theorem layerOne_query_exp_sum {m n p extraRows extraCols : ℕ}
    (bias : Fin n → ℝ) (a : Fin m → ℝ) (B : Matrix (Fin m) (Fin p) ℝ) (t : ℝ) (i : Fin n) :
    let H := hardInput (extraRows := extraRows) (extraCols := extraCols) bias a B t
    (∑ j, maskedWeight hardTime ((hardLayerOne p extraCols).scores H) (queryToken i) j) =
      Real.exp (bias i) + (m : ℝ) + i.val + 1 := by
  dsimp only
  simp_rw [maskedWeight, layerOne_scores]
  rw [sum_query_prefix]
  simp [hardInput, queryToken, dataToken, editedToken, biasCoord, flagCoord, Finset.sum_const, nsmul_eq_mul,
    Fin.card_Iic] <;> ring

theorem layerOne_query_edit {m n p extraRows extraCols : ℕ}
    (scale : Fin n → ℝ) (hscale₀ : ∀ i, 0 < scale i) (hscale₁ : ∀ i, scale i < 1)
    (a : Fin m → ℝ) (B : Matrix (Fin m) (Fin p) ℝ) (t : ℝ) (i : Fin n) :
    let H := hardInput (extraRows := extraRows) (extraCols := extraCols) (firstLayerBias (m := m) scale) a B t
    (hardLayerOne p extraCols).hidden hardTime H (queryToken i) editCoord = scale i * t := by
  classical
  let bias := firstLayerBias (m := m) scale
  let H := hardInput (extraRows := extraRows) (extraCols := extraCols) bias a B t
  let P := causalWeightMatrix hardTime ((hardLayerOne p extraCols).scores H)
  have hz (j : HardToken m n extraRows) : H j editCoord = if j = editedToken then t else 0 := by
    rcases j with u | (j | (k | e))
    · cases u
      simp [H, hardInput, editedToken, editCoord]
    · simp [H, hardInput, editedToken, editCoord]
    · simp [H, hardInput, editedToken, editCoord]
    · simp [H, hardInput, editedToken, editCoord]
  have hrow : H (queryToken i) editCoord = 0 := by simp [H, hardInput, queryToken, editCoord]
  have hp : P (queryToken i) editedToken = scale i := by
    change maskedWeight hardTime ((hardLayerOne p extraCols).scores H) (queryToken i) editedToken /
      (∑ j, maskedWeight hardTime ((hardLayerOne p extraCols).scores H) (queryToken i) j) = _
    rw [layerOne_query_exp_sum bias a B t i]
    simp only [maskedWeight, if_pos (time_edit_le i), layerOne_scores]
    have hb : H (queryToken i) biasCoord = bias i := by simp [H, hardInput, queryToken, biasCoord]
    have hf : H editedToken flagCoord = 1 := by simp [H, hardInput, editedToken, flagCoord]
    rw [hb, hf, mul_one]
    exact firstLayerBias_weight scale i (hscale₀ i) (hscale₁ i)
  change (hardLayerOne p extraCols).hidden hardTime H (queryToken i) editCoord = _
  rw [layerOne_hidden, hrow, zero_add]
  change (∑ j, P (queryToken i) j * (if editCoord = editCoord then H j editCoord else 0)) = _
  simp only [if_true]
  simp_rw [hz]
  rw [Finset.sum_eq_single editedToken]
  · rw [if_pos rfl, hp]
  · intro j _ hj
    simp [hj]
  · simp

theorem layerTwo_data {m n p extraRows extraCols : ℕ}
    (H : Matrix (HardToken m n extraRows) (HardFeature p extraCols) ℝ)
    (i : HardToken m n extraRows) (f : Fin p) :
    (hardLayerTwo p extraCols).hidden hardTime H i (dataCoord f) =
      H i (dataCoord f) + ∑ j, causalWeightMatrix hardTime ((hardLayerTwo p extraCols).scores H) i j *
        H j (dataCoord f) := by
  change (H + causalWeightMatrix hardTime ((hardLayerTwo p extraCols).scores H) * (H * dataProjection p extraCols) * (1 : Matrix (HardFeature p extraCols) (HardFeature p extraCols) ℝ))
    i (dataCoord f) = _
  rw [Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
  apply congrArg (fun x => H i (dataCoord f) + x)
  apply Finset.sum_congr rfl
  intro j _
  simp [dataProjection, Matrix.mul_diagonal, dataCoord]

theorem layerTwo_scores {m n p extraRows extraCols : ℕ}
    (H : Matrix (HardToken m n extraRows) (HardFeature p extraCols) ℝ) (i j : HardToken m n extraRows) :
    (hardLayerTwo p extraCols).scores H i j = H i editCoord * H j keyCoord :=
  routed_scores H editCoord keyCoord editCoord i j

def hardExpTable {m n : ℕ} (scale : Fin n → ℝ) (a : Fin m → ℝ) (t : ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j => Real.exp (scale i * a j * t)

def hardAttentionMatrix {m n : ℕ} (scale : Fin n → ℝ) (a : Fin m → ℝ) (t : ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j => hardExpTable scale a t i j / ((i.val : ℝ) + 2 + ∑ h, hardExpTable scale a t i h)

theorem hardAttentionNormalization_inverse {m n : ℕ} (scale : Fin n → ℝ) (a : Fin m → ℝ)
    (t : ℝ) (i : Fin n) (j : Fin m) :
    let P := hardAttentionMatrix scale a t
    let E := hardExpTable scale a t
    0 < 1 - ∑ h, P i h ∧ E i j = ((i.val : ℝ) + 2) * P i j / (1 - ∑ h, P i h) := by
  let E := hardExpTable scale a t
  let P := hardAttentionMatrix scale a t
  let c := (i.val : ℝ) + 2
  let s := ∑ h, E i h
  have hc : 0 < c := by dsimp [c]; positivity
  have hs : 0 ≤ s := Finset.sum_nonneg (fun h _ => (Real.exp_pos (scale i * a h * t)).le)
  have hd : 0 < c + s := add_pos_of_pos_of_nonneg hc hs
  have hsum : (∑ h, P i h) = s / (c + s) := by
    change (∑ h, E i h / (c + s)) = _
    rw [← Finset.sum_div]
  have hgap : 1 - ∑ h, P i h = c / (c + s) := by
    rw [hsum]
    field_simp [hd.ne'] <;> ring
  refine ⟨by rw [hgap]; exact div_pos hc hd, ?_⟩
  rw [hgap]
  change E i j = c * (E i j / (c + s)) / (c / (c + s))
  field_simp [hc.ne', hd.ne'] <;> ring

private def storedKey {m n extraRows : ℕ} (a : Fin m → ℝ) : HardToken m n extraRows → ℝ
  | .inr (.inl j) => a j
  | _ => 0

private def storedData {m n p extraRows : ℕ} (B : Matrix (Fin m) (Fin p) ℝ) (f : Fin p) :
    HardToken m n extraRows → ℝ
  | .inr (.inl j) => B j f
  | _ => 0

private theorem storedData_sum {m n p extraRows : ℕ} (B : Matrix (Fin m) (Fin p) ℝ) (f : Fin p)
    (w : HardToken m n extraRows → ℝ) :
    (∑ j, w j * storedData B f j) = ∑ j : Fin m, w (dataToken j) * B j f := by
  simp [Fintype.sum_sum_type, storedData, dataToken]

/-- Third-layer value cache of the actual two residual attention
layers, followed by the identity value projection. -/
def thirdValueCache {m n p extraRows extraCols : ℕ}
    (H : Matrix (HardToken m n extraRows) (HardFeature p extraCols) ℝ) :
    Matrix (HardToken m n extraRows) (HardFeature p extraCols) ℝ :=
  ((hardLayerThree p extraCols).cache
    ((hardLayerTwo p extraCols).hidden hardTime ((hardLayerOne p extraCols).hidden hardTime H))).2

/-- Theorem 1.1's finite embedding. Arbitrary extra rows and features
are allowed. Exactly one scalar from the first token is edited. -/
theorem thirdValueCache_matrix_product {m n p extraRows extraCols : ℕ}
    (scale : Fin n → ℝ) (hscale₀ : ∀ i, 0 < scale i) (hscale₁ : ∀ i, scale i < 1)
    (a : Fin m → ℝ) (B : Matrix (Fin m) (Fin p) ℝ) (t : ℝ) (i : Fin n) (f : Fin p) :
    let X := hardInput (extraRows := extraRows) (extraCols := extraCols) (firstLayerBias (m := m) scale) a B 0
    thirdValueCache (X + scalarEdit t) (queryToken i) (dataCoord f) =
      (hardAttentionMatrix scale a t * B) i f := by
  let bias := firstLayerBias (m := m) scale
  let H₀ := hardInput (extraRows := extraRows) (extraCols := extraCols) bias a B t
  let H₁ := (hardLayerOne p extraCols).hidden hardTime H₀
  let S := (hardLayerTwo p extraCols).scores H₁
  have hq : H₁ (queryToken i) editCoord = scale i * t := layerOne_query_edit scale hscale₀ hscale₁ a B t i
  have hkey (j : HardToken m n extraRows) : H₁ j keyCoord = storedKey a j := by
    change (hardLayerOne p extraCols).hidden hardTime H₀ j keyCoord = _
    rw [layerOne_preserves_other _ _ _ (by simp [keyCoord,editCoord])]
    rcases j with u | (j | (j | j)) <;> simp [H₀, hardInput, keyCoord, storedKey]
  have hvalue (j : HardToken m n extraRows) : H₁ j (dataCoord f) = storedData B f j := by
    change (hardLayerOne p extraCols).hidden hardTime H₀ j (dataCoord f) = _
    rw [layerOne_preserves_other _ _ _ (by simp [dataCoord,editCoord])]
    rcases j with u | (j | (j | j)) <;> simp [H₀, hardInput, dataCoord, storedData]
  have hs (j : HardToken m n extraRows) : S (queryToken i) j = (scale i * t) * storedKey a j := by
    change (hardLayerTwo p extraCols).scores H₁ (queryToken i) j = _
    rw [layerTwo_scores, hq, hkey]
  have hw (j : Fin m) : Real.exp ((scale i * t) * a j) = hardExpTable scale a t i j := by
    change Real.exp ((scale i * t) * a j) = Real.exp (scale i * a j * t)
    congr 1
    ring
  have hden : (∑ j, maskedWeight hardTime S (queryToken i) j) =
      (i.val : ℝ) + 2 + ∑ j, hardExpTable scale a t i j := by
    simp_rw [maskedWeight, hs]
    rw [sum_query_prefix]
    simp [storedKey, editedToken, dataToken, queryToken, Finset.sum_const, nsmul_eq_mul, Fin.card_Iic, hw] <;> ring
  have hp (j : Fin m) : causalWeightMatrix hardTime S (queryToken i) (dataToken j) =
      hardAttentionMatrix scale a t i j := by
    change maskedWeight hardTime S (queryToken i) (dataToken j) /
      (∑ k, maskedWeight hardTime S (queryToken i) k) = _
    rw [hden, maskedWeight, if_pos (time_data_le i j), hs]
    change Real.exp ((scale i * t) * a j) / _ = _
    rw [hw]
    rfl
  dsimp only
  rw [hardInput_single_edit]
  change (((hardLayerTwo p extraCols).hidden hardTime H₁) * (1 : Matrix (HardFeature p extraCols) (HardFeature p extraCols) ℝ)) (queryToken i) (dataCoord f) = _
  rw [Matrix.mul_one, layerTwo_data, hvalue]
  simp only [hvalue,storedData, queryToken, zero_add]
  change (∑ j, causalWeightMatrix hardTime S (queryToken i) j * storedData B f j) = _
  rw [storedData_sum, Matrix.mul_apply]
  simp_rw [hp]

/-- Frequencies of the hard instance, with zero-based matrix indices. -/
def paperLambda {m n : ℕ} (ρ : ℝ) (i : Fin n) : ℝ := ρ ^ (i.val * m + 1)
def paperKey {m : ℕ} (ρ : ℝ) (j : Fin m) : ℝ := ρ ^ j.val

theorem paperLambda_pos {m n : ℕ} (ρ : ℝ) (hρ : 0 < ρ) (i : Fin n) :
    0 < paperLambda (m := m) ρ i := pow_pos hρ _

theorem paperLambda_lt_one {m n : ℕ} (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (i : Fin n) :
    paperLambda (m := m) ρ i < 1 := pow_lt_one₀ hρ₀ hρ₁ (by omega)

theorem paperFrequency {m n : ℕ} (ρ : ℝ) (i : Fin n) (j : Fin m) :
    paperLambda (m := m) ρ i * paperKey ρ j = ρ ^ (i.val * m + j.val + 1) := by
  rw [paperLambda, paperKey, ← pow_add]
  congr 1
  omega

theorem paddedHardLayout_card {N d m n p : ℕ} (hN : 1 + m + n ≤ N) (hd : p + 4 ≤ d) :
    Fintype.card (HardToken m n (N - (1 + m + n))) = N ∧
      Fintype.card (HardFeature p (d - (p + 4))) = d := by
  simp only [HardToken, HardFeature, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- The source construction for every feasible shape and every
choice of the fixed data factor B. -/
theorem paperThirdValueCache_matrix_product {N d m n p : ℕ} (hN : 1 + m + n ≤ N) (hd : p + 4 ≤ d)
    (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (B : Matrix (Fin m) (Fin p) ℝ) (t : ℝ) (i : Fin n) (f : Fin p) :
    let scale := paperLambda (m := m) ρ
    let a := paperKey (m := m) ρ
    let X := hardInput (extraRows := N - (1 + m + n)) (extraCols := d - (p + 4))
      (firstLayerBias (m := m) scale) a B 0
    thirdValueCache (X + scalarEdit t) (queryToken i) (dataCoord f) =
      (hardAttentionMatrix scale a t * B) i f :=
  thirdValueCache_matrix_product (paperLambda (m := m) ρ) (paperLambda_pos ρ hρ₀)
    (paperLambda_lt_one ρ hρ₀.le hρ₁) (paperKey ρ) B t i f

end HardInstance

end

end MatrixComplexity.TransformerCacheUpdates
