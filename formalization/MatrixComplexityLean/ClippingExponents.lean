import MatrixComplexityLean.ClippingPlainLower
import MatrixComplexityLean.ClippingFiniteBound
import MatrixComplexityLean.ClippingAlgorithms
import MatrixComplexityLean.EqualOuterCircuitGrowth

/-!
# The two cost exponents for exact gradient clipping

All sizes are positive, with an arbitrary value of one at N = 0.
The matrix exponent can be defined by ordinary big-O arithmetic work
or by exact rank. Both definitions below give the same real value.
-/

noncomputable section

namespace MatrixComplexity.PerExampleGradientClipping

open CircuitWork AsymptoticCosts DeltaRule Filter Set

variable {a b t x y : ℝ} {N : ℕ}

def dim (a : ℝ) (N : ℕ) := max 1 ⌈(N:ℝ)^a⌉₊

theorem dim_pos (a : ℝ) (N : ℕ) : 0 < dim a N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

instance : NeZero (dim a N) := ⟨(dim_pos _ _).ne'⟩

theorem dim_eq (a : ℝ) (hn : 1 ≤ N) : dim a N = ⌈(N:ℝ)^a⌉₊ :=
  max_eq_right (Nat.ceil_pos.mpr (by positivity))

@[simp] theorem dim_zero (N : ℕ) : dim 0 N = 1 := by simp [dim]

theorem dim_le (hN : 1 ≤ N) (h : x ≤ y) : dim x N ≤ dim y N := by
  rw [dim_eq _ hN,dim_eq _ hN]
  exact Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) h)

theorem dim_min (hN : 1 ≤ N) (x y : ℝ) : min (dim x N) (dim y N) = dim (min x y) N := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (dim_le hN h)]
  · rw [min_eq_right h,min_eq_right (dim_le hN h)]

theorem dim_max (hN : 1 ≤ N) (x y : ℝ) : max (dim x N) (dim y N) = dim (max x y) N := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (dim_le hN h)]
  · rw [max_eq_left h,max_eq_left (dim_le hN h)]

theorem dim_ge (a : ℝ) (N : ℕ) : (N:ℝ)^a ≤ dim a N :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

theorem dim_growth (ha : 0 ≤ a) : PowerGrowth (fun N => (dim a N:ℝ)) a := by
  apply PowerGrowth.mono (PowerGrowth.ceil_pow ha) (PowerGrowth.ceil_pow ha)
  all_goals filter_upwards [eventually_ge_atTop 1] with n hn; simp [dim_eq _ hn]

def P (a b t : ℝ) := rankOmega a (b+t) a
def S (a b t : ℝ) := b + rankOmega (min a t) (max a t) (min a t)

def plainCost (a b t : ℝ) (N : ℕ) := (treeCost (plain (dim b N) (dim t N) (dim a N)) : ℝ)
def firstCost (a b t : ℝ) (N : ℕ) := (treeCost (first (dim b N) (dim t N) (dim a N)) : ℝ)
def fullCost (a b t : ℝ) (N : ℕ) := (treeCost (full (dim b N) (dim t N) (dim a N)) : ℝ)

def WorkBound (x y τ : ℝ) :=
  ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∃ s : ℕ, DF
    (matrixMap (Fin (dim x N)) (Fin (dim y N)) (Fin (dim x N))) s ∧ (s:ℝ) ≤ C*(N:ℝ)^τ

def workOmega (x y : ℝ) := sInf {τ | WorkBound x y τ}

theorem rank_of_matrix_df {m p n s : ℕ}
    (h : DF (matrixMap (Fin m) (Fin p) (Fin n)) s) : Nonempty (RectDecomp m p n (2*s)) := by
  let X := ProductIn (Fin m) (Fin p) (Fin n)
  let A (z : Data X) : Matrix (Fin m) (Fin p) ℝ := fun i j => z (.inl (i,j))
  let B (z : Data X) : Matrix (Fin p) (Fin n) ℝ := fun i j => z (.inr (i,j))
  let l (p : Fin m × Fin p) : Data X :=
    Sum.elim (fun q => Matrix.single p.1 p.2 (1:ℝ) q.1 q.2) (fun _ => 0)
  let r (p : Fin p × Fin n) : Data X :=
    Sum.elim (fun q => 0) (fun q => Matrix.single p.1 p.2 (1:ℝ) q.1 q.2)
  apply local_matrix_decomposition isOpen_univ univ_nonempty A B l r _ _ (h.asEAC univ)
  all_goals
    intro z i j u v
    ext
    simp only [A,B,l,r,slice,Sum.elim_inl,Sum.elim_inr,Matrix.add_apply,Matrix.smul_apply,
      mul_zero,add_zero,smul_eq_mul] <;> rfl

theorem work_exponent (hx : 0 ≤ x) (hy : 0 ≤ y) : workOmega x y = rankOmega x y x := by
  have hU (ε : ℝ) (he : 0 < ε) : WorkBound x y (rankOmega x y x+ε) := by
    obtain ⟨C,hC,h⟩ := equal_outer_work (M := dim x) (P := dim y) hx hy
      (dim_growth hx) (dim_growth hy) (by rintro rfl; simp) (by rintro rfl; simp) ε he
    refine ⟨C,hC,?_⟩
    filter_upwards [h] with n hn
    exact ⟨_,(cyclicWork_spec _ _).1.get (by simp) (by simp) (by simp),hn⟩
  have hL : ∀ τ ∈ {τ | WorkBound x y τ}, rankOmega x y x ≤ τ := by
    rintro τ ⟨C,hC,h⟩
    have hw : WeightedRankBigO x y x τ := by
      refine ⟨2*C,by positivity,?_⟩
      filter_upwards [h,eventually_ge_atTop 1] with n hn h1
      obtain ⟨s,hs,hcost⟩ := hn
      rw [dim_eq x h1,dim_eq y h1] at hs
      exact ⟨_,rank_of_matrix_df hs,by push_cast; linarith⟩
    rcases hx.eq_or_lt with e|h
    · subst x
      rw [rankOmega_outer_zero hy]
      exact outer_zero_lower hy τ hw
    · rw [rankOmega_equalOuter h hy]; exact weightedRank_lower h hy hw
  exact le_antisymm (le_of_forall_pos_le_add fun ε he =>
    csInf_le ⟨_,hL⟩ (hU ε he)) (le_csInf ⟨_,hU 1 zero_lt_one⟩ hL)

end MatrixComplexity.PerExampleGradientClipping
