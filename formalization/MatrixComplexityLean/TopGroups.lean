import MatrixComplexityLean.TopBini

/-! # Uniform constants for groups with spare slots -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


variable {n d b g l : ℕ}

def charge (n d : ℕ) := (n:ℝ) * (d:ℝ)^(ω-1)
def factor := 16*(32:ℝ)^(ω-1)
theorem factor_pos : 0 < factor := by unfold factor; positivity

structure Packing (n d b g : ℕ) : Prop where
  bmin : 1 < b
  gmin : 0 < g
  rows : g*b ≤ n
  labels : ∀ l, 2*l ≤ n → g + (g*(b*2)+l) ≤ n
  width : b + (b+b) + 2 ≤ d
  tests : n*d ≤ 512*(g*b^2)
  cost : charge n d ≤ factor * ((g:ℝ)*(b:ℝ)^ω)

theorem packing (hd : 32 ≤ d) (hn : d ≤ n) : ∃ b g, Packing n d b g := by
  let b := d/16
  let g := n/(8*b)
  have h1 : 1 < b := by unfold b; omega
  have hb : d ≤ 32*b := by unfold b; omega
  have hbn : 8*b ≤ n := by unfold b; omega
  have h2 : 0 < g := Nat.div_pos hbn (by omega)
  have h3 : g*(8*b) ≤ n := Nat.div_mul_le_self ..
  have h4 : n < (g+1)*(8*b) := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
  have h5 : n ≤ 16*(g*b) := by nlinarith [Nat.mul_le_mul_right b (show 1 ≤ g from h2)]
  have hg : g ≤ g*b := by nlinarith
  have h6 : 8*(g*b) ≤ n := by nlinarith
  refine ⟨b,g,h1,h2,by omega,?_,by unfold b; omega,?_,?_⟩
  · intro l hl
    rw [← mul_assoc]
    omega
  · exact (Nat.mul_le_mul h5 hb).trans_eq (by ring)
  · have hb' : 0 < (b:ℝ) := by positivity
    have hn' : (n:ℝ) ≤ 16*((g:ℝ)*b) := by exact_mod_cast h5
    have hd' : (d:ℝ) ≤ 32*(b:ℝ) := by exact_mod_cast hb
    apply (mul_le_mul hn' (Real.rpow_le_rpow (by positivity) hd' (by linarith [two_le_omega]))
      (by positivity) (by positivity)).trans_eq
    unfold factor
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 32) hb'.le,
      show (b:ℝ)^ω = (b:ℝ)^(ω-1)*b by rw [← Real.rpow_add_one hb'.ne',sub_add_cancel]]
    ring

theorem Packing.labels_single (p : Packing n d b g) (hl : 2*l ≤ n) : g+(g*b+l) ≤ n := by
  have := p.labels l hl
  rw [← mul_assoc] at this
  omega

theorem group_cost {s t : ℕ} (p : Packing n d b g)
    (h : Border (products g b b b) (t*s)) :
    charge n d ≤ factor * (t:ℝ) * s := by
  rw [mul_assoc,← Nat.cast_mul]
  exact p.cost.trans (mul_le_mul_of_nonneg_left (schonhage p.gmin p.bmin h) factor_pos.le)

end MatrixComplexity.BatchedTop1
