import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Wronskian nonvanishing from independence on open subintervals

Divide by one nonzero member on a smaller open region. The new family has
a constant first member, so the determinant reduces to the Wronskian
of the derivatives of the other members.
-/

namespace MatrixComplexity.PreprocessedAttention

open Filter Matrix Set
open scoped Topology ContDiff

noncomputable section

def finWronskian {n : ℕ} (f : Fin n → ℝ → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun r j => iteratedDeriv r.val (f j) t

def LocallyIndependent {n : ℕ} (f : Fin n → ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ V ⊆ U, IsOpen V → V.Nonempty → ∀ c : Fin n → ℝ,
    (∀ t ∈ V, (∑ i, c i * f i t) = 0) → ∀ i, c i = 0

private theorem finWronskian_product {n : ℕ} (f : Fin n → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hf : ∀ i, AnalyticAt ℝ (f i) t) (hu : AnalyticAt ℝ u t) :
    (finWronskian (fun j x => f j x * u x) t).det = u t ^ n * (finWronskian f t).det := by
  let L : Matrix (Fin n) (Fin n) ℝ :=
    fun r h => (r.val.choose h.val : ℝ) * iteratedDeriv (r.val - h.val) u t
  have hL : L.IsLowerTriangular := by
    intro i j hij
    change (i.val.choose j.val : ℝ) * iteratedDeriv (i.val - j.val) u t = 0
    simp [Nat.choose_eq_zero_of_lt (show i.val < j.val from hij)]
  have hdetL : L.det = u t ^ n := by
    rw [det_of_isLowerTriangular L hL]
    simp [L]
  have hmul : finWronskian (fun j x => f j x * u x) t = L * finWronskian f t := by
    ext r j
    change iteratedDeriv r.val (f j * u) t = ∑ h : Fin n,
      (r.val.choose h.val : ℝ) * iteratedDeriv (r.val - h.val) u t * iteratedDeriv h.val (f j) t
    have h₁ : ContDiffAt ℝ r.val (f j) t := (hf j).contDiffAt
    have h₂ : ContDiffAt ℝ r.val u t := hu.contDiffAt
    rw [iteratedDeriv_mul h₁ h₂]
    let term (h : ℕ) :=
      (r.val.choose h : ℝ) * iteratedDeriv (r.val - h) u t * iteratedDeriv h (f j) t
    have hrange : Finset.range (r.val + 1) ⊆ Finset.range n := Finset.range_mono r.isLt
    rw [show (∑ h : Fin n, (r.val.choose h.val : ℝ) * iteratedDeriv (r.val - h.val) u t *
        iteratedDeriv h.val (f j) t) = ∑ h ∈ Finset.range n, term h from Fin.sum_univ_eq_sum_range term n]
    calc
      _ = ∑ h ∈ Finset.range (r.val + 1), term h := by
        apply Finset.sum_congr rfl
        intro h _
        dsimp [term]
        ac_rfl
      _ = _ := by
        apply Finset.sum_subset hrange
        intro h _ hlarge
        have hgt : r.val < h := Nat.lt_of_succ_le (Nat.le_of_not_gt (fun hh => hlarge (Finset.mem_range.mpr hh)))
        simp [term, Nat.choose_eq_zero_of_lt hgt]
  rw [hmul, Matrix.det_mul, hdetL]

private theorem finWronskian_const_head {n : ℕ} (g : Fin n → ℝ → ℝ) (t : ℝ) :
    (finWronskian (Fin.cases (fun _ => 1) g) t).det = (finWronskian (fun i => deriv (g i)) t).det := by
  let M := finWronskian (Fin.cases (fun _ => 1) g) t
  have htop : M 0 0 = 1 := by simp [M, finWronskian]
  have hzero (i : Fin n) : M i.succ 0 = 0 := by
    simp [M, finWronskian, iteratedDeriv_succ']
  have hsub : M.submatrix Fin.succ Fin.succ = finWronskian (fun i => deriv (g i)) t := by
    ext i j
    simp [M, finWronskian, iteratedDeriv_succ']
  change M.det = _
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, htop, Fin.succAbove_zero, hsub,
    hzero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

/-- An analytic family with independent restrictions on every nonempty
open subset has a nonsingular Wronskian at some point of each such set. -/
theorem exists_finWronskian_det_ne_zero {n : ℕ} (f : Fin n → ℝ → ℝ)
    (U : Set ℝ) (hU : IsOpen U) (hne : U.Nonempty)
    (hf : ∀ i t, t ∈ U → AnalyticAt ℝ (f i) t) (hind : LocallyIndependent f U) :
    ∃ t ∈ U, (finWronskian f t).det ≠ 0 := by
  induction n generalizing U with
  | zero =>
    obtain ⟨t, ht⟩ := hne
    exact ⟨t, ht, by simp⟩
  | succ n ih =>
    have hhead : ∃ x ∈ U, f 0 x ≠ 0 := by
      by_contra! hz
      have hc := hind U Subset.rfl hU hne (Fin.cases 1 fun _ => 0) (fun x hx => by
        simp [Fin.sum_univ_succ, hz x hx]) 0
      norm_num at hc
    let W := U ∩ (f 0) ⁻¹' ({(0 : ℝ)}ᶜ : Set ℝ)
    have hcont : ContinuousOn (f 0) U := fun x hx => (hf 0 x hx).continuousAt.continuousWithinAt
    have hW : IsOpen W := hcont.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
    have hWne : W.Nonempty := by
      obtain ⟨x, hx, hnonzero⟩ := hhead
      exact ⟨x, hx, hnonzero⟩
    let g (i : Fin n) (x : ℝ) := f i.succ x / f 0 x
    have hg (i : Fin n) (x : ℝ) (hx : x ∈ W) : AnalyticAt ℝ (g i) x :=
      (hf i.succ x hx.1).div (hf 0 x hx.1) hx.2
    have hderiv : LocallyIndependent (fun i => deriv (g i)) W := by
      intro V hVW hV hneV c hzero
      obtain ⟨x, hx⟩ := hneV
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hx)
      let B := Metric.ball x r
      let G (z : ℝ) := ∑ i, c i * g i z
      have hd (z : ℝ) (hz : z ∈ B) : HasDerivAt G (∑ i, c i * deriv (g i) z) z := by
        exact HasDerivAt.fun_sum (fun i _ =>
          ((hg i z (hVW (hball hz))).differentiableAt.hasDerivAt).const_mul (c i))
      obtain ⟨a, ha⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
        (convex_ball x r).isPreconnected (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
          (fun z hz => by simpa only [(hd z hz).deriv, Pi.zero_apply] using hzero z (hball hz))
      let full : Fin (n + 1) → ℝ := Fin.cases (-a) c
      have hrel (z : ℝ) (hz : z ∈ B) : (∑ i, full i * f i z) = 0 := by
        have hden : f 0 z ≠ 0 := (hVW (hball hz)).2
        have hsum : (∑ i : Fin n, c i * f i.succ z) = G z * f 0 z := by
          dsimp only [G, g]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_assoc, div_mul_cancel₀ _ hden]
        rw [Fin.sum_univ_succ]
        simp only [full, Fin.cases_zero, Fin.cases_succ, hsum, ha z hz, neg_mul, neg_add_cancel]
      have hall := hind B (hball.trans (hVW.trans inter_subset_left)) Metric.isOpen_ball
        ⟨x, Metric.mem_ball_self hr⟩ full hrel
      intro i
      exact hall i.succ
    obtain ⟨t, ht, hnonzero⟩ := ih (fun i => deriv (g i)) W hW hWne
      (fun i x hx => (hg i x hx).deriv) hderiv
    let G : Fin (n + 1) → ℝ → ℝ := Fin.cases (fun _ => 1) g
    have hG (i : Fin (n + 1)) : AnalyticAt ℝ (G i) t := Fin.cases analyticAt_const (fun j => hg j t ht) i
    have hm : finWronskian f t = finWronskian (fun i x => G i x * f 0 x) t := by
      ext r i
      change iteratedDeriv r.val (f i) t = iteratedDeriv r.val (fun x => G i x * f 0 x) t
      apply Filter.EventuallyEq.iteratedDeriv_eq
      filter_upwards [hW.mem_nhds ht] with x hx
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [G]
      · simpa only [G, Fin.cases_succ, g] using (div_mul_cancel₀ (f j.succ x) (show f 0 x ≠ 0 from hx.2)).symm
    refine ⟨t, ht.1, ?_⟩
    rw [hm, finWronskian_product G (f 0) t hG (hf 0 t ht.1)]
    change (f 0 t) ^ (n + 1) *
      (finWronskian (Fin.cases (fun _ => (1 : ℝ)) g) t).det ≠ 0
    rw [finWronskian_const_head]
    exact mul_ne_zero (pow_ne_zero _ (show f 0 t ≠ 0 from ht.2)) hnonzero

end

end MatrixComplexity.PreprocessedAttention
