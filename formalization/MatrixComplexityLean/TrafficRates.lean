import MatrixComplexityLean.TrafficStreaming

/-! # The three main I/O theorems for arbitrary memory sequences -/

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

theorem stream_rate (hm : Capacity M μ) (ha : 0 < α) (hμ : 2*α ≤ μ)
    (hu : μ ≤ 1+α) : NatUpper (attCost α M) (2+2*α-μ) := by
  have hb : 0 < μ-α := by linarith
  have hb' : μ-α ≤ 1 := by linarith
  obtain ⟨c,hc,he⟩ := capacity_slice (y:=μ-α) hm hb ha.le (by linarith)
  have hg := groups_upper (sub_nonneg.mpr hb') c
  have hw := width_upper hb.le c
  have hd : NatUpper (side α) α := (side_growth ha.le).upper
  have ha' := (hg.mul (hg.mul ((hw.scale 6).mul hd))).weaken (show _ ≤ 2+2*α-μ by linarith)
  have hi := nat_rate.weaken (show 1 ≤ 2+2*α-μ by linarith)
  have hj := (((nat_rate.add nat_rate).mul hg).right 3).weaken (show _ ≤ 2+2*α-μ by linarith)
  apply (((ha'.add hj).add (hi.right 3)).add (hi.right 2)).reduce
  filter_upwards [he,eventually_ge_atTop 1] with n hn h1
  haveI : NeZero n := ⟨by omega⟩
  exact (stream_bound (group_fit_n hb' hc h1 hn.1) (side_pos α h1) hn.2).bound

theorem att_upper (hm : Capacity M μ) (ha : 0 < α) (hu : α ≤ 1) (hμ : 0 ≤ μ)
    (hμ' : μ ≤ 1+α) : NatUpper (attCost α M) (upper α μ) := by
  unfold upper
  split
  · exact att_tiles hm ha hu hμ (by assumption)
  · exact stream_rate hm ha (by linarith) hμ'

theorem attention_bounds (spec : SpectralPlacement) (H : SortedFormula)
    (hm : Capacity M μ) (ha : 0 < α) (hu : α ≤ 1) (hμ : 0 ≤ μ) (hμ' : μ ≤ 1+α) :
    Below (attCost α M) (lower α μ) ∧ NatUpper (attCost α M) (upper α μ) :=
  ⟨attention_lower spec H ha hu hm (att_min hm α),att_upper hm ha hu hμ hμ'⟩

theorem square_upper (H : SortedFormula) (hm : Capacity M μ) (hμ : 0 ≤ μ) (hμ' : μ ≤ 2) :
    NatUpper (fun n => cost (attention n n (M n))) (9/4-μ/8) := by
  have h := att_upper hm (α:=1) one_pos le_rfl hμ (by linarith)
  rw [(square_line H hμ hμ').2] at h
  unfold attCost at h
  rw [show side 1 = id by funext n;simp [side]] at h
  exact h

theorem square_growth (spec : SpectralPlacement) (H : SortedFormula) (hm : Capacity M μ)
    (hμ : 0 ≤ μ) (hμ' : μ ≤ 2) :
    SizeRate (fun n => cost (attention n n (M n))) (9/4-μ/8) := by
  refine ⟨square_upper H hm hμ hμ',?_⟩
  have h := independent_rate spec (α:=1) one_pos le_rfl (by linarith) hm (att_min hm 1)
  rw [show 1+5*(1:ℝ)/4-μ/8 = 9/4-μ/8 by ring] at h
  unfold attCost at h
  rw [show side 1 = id by funext n;simp [side]] at h
  exact h

theorem att_endpoint (spec : SpectralPlacement) (H : SortedFormula)
    (hm : Capacity M μ) (ha : 0 < α) (hu : α ≤ 1)
    (he : μ=0 ∨ μ=1+α) : SizeRate (attCost α M) (upper α μ) := by
  obtain ⟨hl,hh⟩ := attention_bounds spec H hm ha hu
    (by rcases he with h|h <;> linarith) (by rcases he with h|h <;> linarith)
  have e : lower α μ = upper α μ := by
    rcases he with rfl|rfl
    · exact (constant_memory H ha hu).1.trans (constant_memory H ha hu).2.symm
    · exact (maximal_memory ha hu).1.trans (maximal_memory ha hu).2.symm
  exact ⟨hh,e ▸ hl⟩

end MatrixComplexity.Communication
