import MatrixComplexityLean.TopFinite
import MatrixComplexityLean.NaturalWorkGrowth

/-! # Quasilinear overheads, exact comparison exponents and simultaneous budgets -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


open AsymptoticCosts DeltaRule

variable {a u : ℝ} {f : ℕ → ℕ} {n d : ℕ}

theorem squareRate : PowerGrowth (fun n : ℕ => ((n*n:ℕ):ℝ)) 2 := by
  simpa [one_add_one_eq_two] using PowerGrowth.nat.mul PowerGrowth.nat

theorem fast_rate (C : ℕ) (hf : PowerGrowth (fun n => (f n:ℝ)) a)
    (ha : 0 < a) : NatUpper (fun n => fast C (f n)) a :=
  ((((show NatUpper f a from hf.upper).add ((NatUpper.const 1).weaken ha.le)).scale C).times
    (((NatUpper.digits_of hf ha).add (NatUpper.const 1)).pow 4))

theorem scale_rate (C : ℕ) : NatUpper (fun n => scaleCost C (n*n)) 2 :=
  (((fast_rate C squareRate (by norm_num)).add squareRate.upper).add
    ((NatUpper.const 1).weaken (by norm_num))).scale _

theorem score_rate (ha : 0 ≤ a) :
    PowerGrowth (fun n => (rectWork n (side a n) n:ℝ)) (rankOmega 1 a 1) := by
  have h := weighted_work_growth zero_le_one ha zero_le_one
  unfold weightedWork at h
  simpa using h

theorem two_le_rect (ha : 0 ≤ a) : 2 ≤ rankOmega 1 a 1 := by
  simpa [one_add_one_eq_two] using (omega_pairs zero_le_one ha zero_le_one).2.2

theorem bits_square : NatUpper (fun n => bits (n*n)) 0 :=
  NatUpper.digits_of squareRate (by norm_num)

theorem round_rate (C : ℕ) (ha : 0 ≤ a) :
    NatUpper (fun n => roundWork C n (side a n)) (rankOmega 1 a 1) := by
  have he := two_le_rect ha
  have hs : NatUpper (fun n => rectWork n (side a n) n + n*n) (rankOmega 1 a 1) :=
    NatUpper.add (score_rate ha).upper (NatUpper.weaken squareRate.upper he)
  have hm : NatUpper (fun n => n*n+fast C (n*n)) 2 :=
    NatUpper.add squareRate.upper (fast_rate C squareRate (by norm_num))
  have ht : PowerGrowth (fun n : ℕ => ((2*(n*n)+2*(n*n):ℕ):ℝ)) 2 := by
    simp_rw [show ∀ n : ℕ, 2*(n*n)+2*(n*n) = 4*(n*n) by intro n; ring]
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using squareRate.scale (by norm_num : (0:ℝ)<4)
  exact (bits_square.pre (hs.add (hm.weaken he))).add
    ((hs.add ((scale_rate C).weaken he)).add ((fast_rate C ht (by norm_num)).weaken he))

theorem test_rate (R : ℕ) (ha : 0 ≤ a) :
    NatUpper (fun n => sortingTests R n (side a n)) (1+a) := by
  have hn : NatUpper (fun n => n*side a n) (1+a) :=
    NatUpper.mul PowerGrowth.nat.upper (side_growth ha).upper
  have ht : NatUpper (fun n => 6+2*bits n) 0 :=
    (NatUpper.const 6).add (NatUpper.digits.scale _)
  have he : 0 ≤ 1+a := by linarith
  exact (NatUpper.digits.scale R).pre
    ((((ht.pre (hn.add hn)).right 2).add ((NatUpper.const _).weaken he)).add (bits_square.weaken he))

def sortTotal (C R n d : ℕ) := sortingWork C R n d + sortingTests R n d
def extTotal (C n d : ℕ) := extendedCost C n d + bits (n*n)

theorem sort_total_upper (C R : ℕ) (ha : 0 ≤ a) :
    NatUpper (fun n => sortTotal C R n (side a n)) (rankOmega 1 a 1) :=
  ((NatUpper.digits.scale R).pre (round_rate C ha)).add
    ((test_rate R ha).weaken (omega_pairs zero_le_one ha zero_le_one).1)

theorem ext_total_rate (C : ℕ) (ha : 0 ≤ a) :
    PowerGrowth (fun n => (extTotal C n (side a n):ℝ)) (rankOmega 1 a 1) := by
  have he := two_le_rect ha
  have hu : NatUpper (fun n => rectWork n (side a n) n) (rankOmega 1 a 1) :=
    (score_rate ha).upper
  have ht : NatUpper (fun n => n*(n*14)) 2 := by
    simp_rw [← mul_assoc]
    exact NatUpper.right squareRate.upper _
  refine ⟨NatUpper.add ((bits_square.pre (hu.add (((fast_rate C squareRate
    (by norm_num)).scale 2).weaken he))).add
    ((hu.add (((scale_rate C).scale 3).weaken he)).add (ht.weaken he)))
    (bits_square.weaken (by linarith)), (score_rate ha).lower.transfer zero_lt_one ?_⟩
  filter_upwards with n
  rw [one_mul]
  exact Nat.cast_le.mpr (by unfold extTotal extendedCost; omega)

theorem bits_positive (hn : 0 < n) : 1 ≤ bits n :=
  (show 1 ≤ bits 1 by decide).trans (bits_le hn)

theorem bits_mul_self (n : ℕ) : bits (n*n) ≤ 2*bits n := by
  apply Nat.clog_le_of_le_pow
  rw [two_mul,pow_add]
  have := bits_cap n
  nlinarith

theorem tests_explicit (hn : 0 < n) (hd : 0 < d) (R : ℕ) :
    sortingTests R n d ≤ 35*R*(n*d)*bits n^2 := by
  have h1 := bits_positive hn
  have h2 := bits_mul_self n
  have hnd := Nat.mul_pos hn hd
  have h3 : roundTests n d ≤ 35*(n*d)*bits n := by
    unfold roundTests infoBits
    have h4 := Nat.mul_le_mul_left (n*d) h1
    have h5 := Nat.mul_le_mul_right (bits n) (show 1 ≤ n*d from hnd)
    nlinarith
  exact (Nat.mul_le_mul_left (R*bits n) h3).trans_eq (by ring)

theorem sort_total_rate (C R : ℕ) (hR : 0 < R) (ha : 0 ≤ a) :
    PowerGrowth (fun n => (sortTotal C R n (side a n):ℝ)) (rankOmega 1 a 1) := by
  refine ⟨sort_total_upper C R ha,(score_rate ha).lower.transfer zero_lt_one ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [one_mul,Nat.cast_le]
  apply le_trans _ (Nat.le_add_right ..)
  exact (show rectWork n (side a n) n ≤ roundWork C n (side a n) by
    unfold roundWork signWork; omega).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hR (bits_positive hn)))

end MatrixComplexity.BatchedTop1
