import MatrixComplexityLean.RidgeSeries

/-! # Passing log derivatives to the residue field -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]


variable [Algebra ℂ K]

structure Place (K : Type) [Field K] [Algebra ℂ K] where
  At : K → K → Prop
  scalar : ∀ c, At (algebraMap ℂ K c) (algebraMap ℂ K c)
  unique : ∀ {x u v}, At x u → At x v → u = v
  plus : ∀ {x y u v}, At x u → At y v → At (x+y) (u+v)
  minus : ∀ {x y u v}, At x u → At y v → At (x-y) (u-v)
  times : ∀ {x y u v}, At x u → At y v → At (x*y) (u*v)
  recip : ∀ {x u}, At x u → u ≠ 0 → At x⁻¹ u⁻¹

namespace Place

variable {M : Place K} {x y u v : K}

theorem zero (M : Place K) : M.At 0 0 := by simpa using M.scalar 0
theorem one (M : Place K) : M.At 1 1 := by simpa using M.scalar 1
theorem rat (M : Place K) (a : ℚ) : M.At (a:K) (a:K) := by simpa using M.scalar (a:ℂ)

theorem At.add (h : M.At x u) (k : M.At y v) : M.At (x+y) (u+v) := M.plus h k
theorem At.sub (h : M.At x u) (k : M.At y v) : M.At (x-y) (u-v) := M.minus h k
theorem At.mul (h : M.At x u) (k : M.At y v) : M.At (x*y) (u*v) := M.times h k
theorem At.inv (h : M.At x u) (hu : u ≠ 0) : M.At x⁻¹ u⁻¹ := M.recip h hu
theorem At.neg (h : M.At x u) : M.At (-x) (-u) := by simpa using M.zero.sub h
theorem At.ne (h : M.At x u) (hu : u ≠ 0) : x ≠ 0 :=
  fun e => hu (M.unique h (e.symm ▸ M.zero : M.At x 0))
theorem At.div (h : M.At x u) (k : M.At y v) (hv : v ≠ 0) : M.At (x/y) (u/v) := by
  simpa only [div_eq_mul_inv] using h.mul (k.inv hv)

theorem total {ι : Type} {f g : ι → K} (s : Finset ι) (h : ∀ i ∈ s, M.At (f i) (g i)) :
    M.At (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using M.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

variable [Algebra ℝ K]

def Small (M : Place K) (d : Diff K) : Prop := ∀ x, M.At (d x / x) 0

theorem Small.act {d : Diff K} (h : M.Small d) (hu : M.At x u) : M.At (d x) 0 := by
  by_cases hn : x = 0
  · simpa [hn] using M.zero
  simpa [div_mul_cancel₀ _ hn] using (h x).mul hu

theorem small_zero (M : Place K) : M.Small (0 : Diff K) :=
  fun x => by simpa using M.zero

theorem Small.add {a b : Diff K} (h : M.Small a) (k : M.Small b) : M.Small (a+b) := by
  intro x
  simpa [add_div] using (h x).add (k x)

theorem Small.sum {ι : Type} [Fintype ι] {d : ι → Diff K} (h : ∀ i, M.Small (d i)) :
    M.Small (∑ i, d i) := by
  classical
  suffices ∀ s : Finset ι, M.Small (∑ i ∈ s, d i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using M.small_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

end Place

variable [Algebra ℝ K] {P : Type}

/-- The log derivatives in five of the six directions have zero residue.
The remaining derivative need only reproduce a weighted target tensor. -/
structure Leading (M : Place K) (V : Filtered P K) (D : Frame I J L K)
    (t : Cube I J L ℂ) (p : L → P) : Prop where
  a : ∀ i, M.Small (D.A i)
  b : ∀ j, M.Small (D.B j)
  c : ∀ l, M.Small (D.C l)
  f : ∀ i j, M.Small (D.F i j)
  g : ∀ i l, M.Small (D.G i l)
  h : ∀ i j l x, x ≠ 0 → M.At (D.H i j l x / x) (algebraMap ℂ K (t (i,j,l)) * V.wt (p l) x)

namespace Leading

variable {M : Place K} {V : Filtered P K} {D : Frame I J L K}
  {t : Cube I J L ℂ} {p : L → P}

theorem log_residue (h : Leading M V D t p) {x : K} (hx : x ≠ 0) (e : I × J × L) :
    M.At ((D.logCross x).abc e) (algebraMap ℂ K (t e) * (V.wt (p e.2.2) x:K)) := by
  rcases e with ⟨i,j,l⟩
  have hc := h.c l x
  simpa [Frame.logCross] using ((((h.a i).act ((h.b j).act hc)).sub ((h.f i j).act hc)).sub
    ((h.g i l).act (h.b j x))).add (h.h i j l x hx)

end Leading

end MatrixComplexity.RidgePrediction
