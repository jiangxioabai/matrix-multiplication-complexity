import MatrixComplexityLean.TrafficOuter

/-! # Optimal product traffic and tiled attention traffic -/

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

def mmCost (α : ℝ) (M : ℕ → ℕ) (n : ℕ) := cost (mm n (side α n) n (M n))
def attCost (α : ℝ) (M : ℕ → ℕ) (n : ℕ) := cost (attention n (side α n) (M n))

theorem mm_min (hm : Capacity M μ) (a : ℝ) :
    ∀ᶠ n in atTop, ComputesIO (mm n (side a n) n (M n)) (mmCost a M n) :=
  hm.legal.mono fun n hn => (scalar_mm hn).minimum

theorem att_min (hm : Capacity M μ) (a : ℝ) : Attain a M (attCost a M) := by
  filter_upwards [hm.legal,eventually_ge_atTop 1] with n hn h1
  haveI : NeZero n := ⟨by omega⟩
  exact (scalar_attention hn).minimum

theorem mm_tiles (hm : Capacity M μ) (ha : 0 < α) (hu : α ≤ 1)
    (hb : 0 ≤ β) (hb' : β ≤ α) (h : 2*β ≤ μ) :
    NatUpper (mmCost α M) (tiled α (2*β)) := by
  have hs := (square_rate.right 2).weaken (tiled_two hu (show 2*β ≤ 2*α by linarith))
  rcases hb.eq_or_lt with h0|hp
  · subst β
    have he : tiled α (2*0) = rankOmega 1 α 1 := by simp [tiled]
    rw [he] at hs ⊢
    exact (((work_rate ha.le).right 3).add hs).reduce
      (hm.legal.mono fun n hn => (scalar_mm hn).bound)
  obtain ⟨c,hc⟩ := fits_tile hm hu hp hb' h
  apply ((tile_rate hu hb hb' c).add hs).reduce
  filter_upwards [hc] with n ⟨hn,hd,hh⟩
  exact (packed_mm hn hd hh).bound

theorem mm_upper (hm : Capacity M μ) (ha : 0 < α) (hu : α ≤ 1) (hμ : 0 ≤ μ) :
    NatUpper (mmCost α M) (mmRate α μ) := by
  unfold mmRate
  split
  · have he := mm_tiles (β:=μ/2) hm ha hu (by linarith) (by linarith) (by linarith)
    rwa [show 2*(μ/2) = μ by ring] at he
  · rw [← threshold hu]
    exact mm_tiles hm ha hu ha.le le_rfl (by linarith)

/-- Theorem 2.5(ii), with variable admissible memory and both regimes. -/
theorem mm_growth (spec : SpectralPlacement) (H : SortedFormula)
    (ha : 0 < α) (hu : α ≤ 1) (hμ : 0 ≤ μ) (hm : Capacity M μ) :
    SizeRate (mmCost α M) (mmRate α μ) := by
  refine ⟨mm_upper hm ha hu hμ,?_⟩
  unfold mmRate
  split
  · exact mm_lower_rate spec H ha hu (by assumption) hm (mm_min hm α)
  · exact mm_large_lower (mm_min hm α)

theorem att_tiles (hm : Capacity M μ) (ha : 0 < α) (hu : α ≤ 1)
    (hμ : 0 ≤ μ) (h : μ ≤ 2*α) : NatUpper (attCost α M) (tiled α μ) := by
  have ht := tiled_two hu h
  have hs : NatUpper (fun n => 4*n*n) (tiled α μ) := by
    simpa [mul_assoc] using ((square_rate.scale 4).weaken ht)
  have hi := nat_rate.weaken (show 1 ≤ tiled α μ by linarith)
  rcases hμ.eq_or_lt with h0|hp
  · subst μ
    have he : tiled α 0 = rankOmega 1 α 1 := by simp [tiled]
    rw [he] at hs hi ⊢
    apply (((((work_rate ha.le).add hs).add hi).right 3).add (hi.right 2)).reduce
    filter_upwards [hm.legal,eventually_ge_atTop 1] with n hn h1
    haveI : NeZero n := ⟨by omega⟩
    exact (scalar_attention hn).bound
  obtain ⟨c,hc⟩ := fits_tile (β:=μ/2) hm hu (by linarith) (by linarith) (by linarith)
  have he := tile_rate (β:=μ/2) hu (by linarith) (by linarith) c
  rw [show 2*(μ/2)=μ by ring] at he
  apply ((he.add ((hs.add hi).right 3)).add (hi.right 2)).reduce
  filter_upwards [hc,eventually_ge_atTop 1] with n ⟨hn,hd,hh⟩ h1
  haveI : NeZero n := ⟨by omega⟩
  exact (packed_attention hn hd hh).bound

end MatrixComplexity.Communication
