import MatrixComplexityLean.TrafficScaling

/-! # The actual cost of the outer multiplication at each aspect ratio -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

open AsymptoticCosts DeltaRule
open MemoryRecomputationAttention (SortedFormula)
variable {x y z α' β γ τ : ℝ} {F G U V W A B C L M T P : ℕ → ℕ}

theorem enlarge (hx : 0 ≤ x) (hn : 1 ≤ n) {c D : ℕ} (hD : 4*(c:ℝ) ≤ (D:ℝ)^x) :
    groups x c n ≤ side x (D*n) := by
  have h : (groups x c n:ℝ) ≤ ((D*n:ℕ):ℝ)^x := by
    unfold groups
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity)]
    calc
      _ ≤ 2 * (c:ℝ) * (2*(n:ℝ)^x) :=
        mul_le_mul_of_nonneg_left (side_bound hx hn) (by positivity)
      _ = 4 * (c:ℝ) * (n:ℝ)^x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hD (by positivity)
  exact_mod_cast h.trans (side_ge x _)

theorem groups_work (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ≤ x) (c : ℕ) :
    NatUpper (fun n => rectWork (groups x c n) (groups y c n) (groups x c n))
      (rankOmega x y x) := by
  rcases hy.eq_or_lt with e|e
  · subst y
    have hs : x+x+0 ≤ rankOmega x 0 x := by simpa using (omega_pairs hx le_rfl hx).2.2
    exact (((groups_upper hx c).mul (groups_upper hx c)).mul
      ((groups_upper le_rfl c).right 2)).weaken hs |>.reduce
      (Eventually.of_forall fun _ => rectWork_le (naiveProvides _ _ _))
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^y) atTop atTop :=
    (tendsto_rpow_atTop e).comp tendsto_natCast_atTop_atTop
  obtain ⟨D,hD,h1⟩ := ((ht.eventually_ge_atTop (4*c)).and (eventually_ge_atTop 1)).exists
  have hd := hD.trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr h1) h)
  have hr := (weighted_work_growth hx hy hx).reindex (scaled_size D h1 natural_rate) one_pos
  rw [one_mul] at hr
  apply NatUpper.reduce (f:=fun n => rectWork (side x (D*n)) (side y (D*n)) (side x (D*n))) hr.upper
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact rectWork_mono (enlarge hx hn hd) (enlarge hy hn hD) (enlarge hx hn hd)

def tileWork (α β : ℝ) (c n : ℕ) :=
  rectWork (groups (1-β) c n) (groups (α-β) c n) (groups (1-β) c n) *
    blockTransfers (width β c n)

theorem tile_rate (ha : α ≤ 1) (hb : 0 ≤ β) (hb' : β ≤ α) (c : ℕ) :
    NatUpper (tileWork α β c) (tiled α (2*β)) := by
  have h := groups_work (sub_nonneg.mpr (hb'.trans ha)) (sub_nonneg.mpr hb')
    (by linarith) c
  have he : NatUpper (fun n => blockTransfers (width β c n)) (β+β) :=
    ((width_upper hb c).scale 9).mul (width_upper hb c)
  unfold tiled
  rw [show 2*β/2=β by ring,show 2*β = β+β by ring,add_comm]
  exact h.mul he

theorem work_rate (ha : 0 ≤ α) :
    NatUpper (fun n => rectWork n (side α n) n) (rankOmega 1 α 1) := by
  have he : side 1 = id := by funext n;simp [side]
  have hi := (weighted_work_growth zero_le_one ha zero_le_one).upper
  unfold weightedWork at hi
  rw [he] at hi
  exact hi

theorem nat_rate : NatUpper id 1 := PowerGrowth.nat.upper
theorem square_rate : NatUpper (fun n => n*n) 2 := by
  rw [show (2:ℝ) = 1+1 by norm_num];exact nat_rate.mul nat_rate

theorem fits_tile (hm : Capacity M μ) (ha : α ≤ 1)
    (hb : 0 < β) (hb' : β ≤ α) (h : 2*β ≤ μ) :
    ∃ c, ∀ᶠ n in atTop,
      n ≤ groups (1-β) c n * width β c n ∧
      side α n ≤ groups (α-β) c n * width β c n ∧
      blockMemory (width β c n) ≤ M n := by
  obtain ⟨c,hc,hh⟩ := capacity_slice hm hb hb.le (by linarith)
  refine ⟨c,?_⟩
  filter_upwards [hh,eventually_ge_atTop 1] with n hn h1
  exact ⟨group_fit_n (hb'.trans ha) hc h1 hn.1, group_fit hb' hc h1 hn.1,
    (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (show width β c n ≤ side β n from Nat.div_le_self _ _)) 4).trans hn.2⟩

end MatrixComplexity.Communication
