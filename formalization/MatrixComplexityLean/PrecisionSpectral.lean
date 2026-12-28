import MatrixComplexityLean.PrecisionModel
import MatrixComplexityLean.VerificationGateRegularity

/-! # Products on spectral balls and integer precision -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


open Real

def OpBound (A : Data (Pair n)) (η : ℝ) : Prop :=
  0 ≤ η ∧ ∀ v : Data (Fin n),
    ∑ i, (∑ j, A (i,j)*v j)^2 ≤ η^2 * ∑ j, (v j)^2

theorem OpBound.entry {A : Data (Pair n)} (ha : OpBound A η) (z : Pair n) :
    |A z| ≤ η := by
  have h := (Finset.single_le_sum
    (f:=fun i => (∑ j, A (i,j) * (Pi.single z.2 1 : Data (Fin n)) j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ z.1)).trans (ha.2 _)
  simp [Pi.single_apply,mul_ite,ite_pow] at h
  nlinarith [sq_abs (A z),ha.1]

theorem unit_of_entries (hn : 0 < n) (x : Data (Pair n))
    (hx : ∀ z, |x z| ≤ 1) : OpBound (fun z => (2*(n:ℝ))⁻¹*x z) 1 := by
  have hn' : 0 < (n:ℝ) := by positivity
  refine ⟨zero_le_one,fun v => ?_⟩
  have hh (i : Fin n) :
      (∑ j, ((2*(n:ℝ))⁻¹*x (i,j))*v j)^2 ≤ n*((2*(n:ℝ))⁻¹)^2*(∑ j, v j^2) := by
    apply (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show (n:ℝ)*((2*(n:ℝ))⁻¹)^2 = ∑ _ : Fin n, ((2*(n:ℝ))⁻¹)^2 by simp]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_pow]
    exact mul_le_of_le_one_right (by positivity) (by nlinarith [abs_le.mp (hx (i,j))])
  apply (Finset.sum_le_sum (fun i _ => hh i)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  field_simp
  nlinarith

abbrev Two (n : ℕ) := Pair n ⊕ Pair n

def balls (n : ℕ) := {x : Data (Two n) | OpBound (x ∘ Sum.inl) 1 ∧ OpBound (x ∘ Sum.inr) 1}
def product (x : Data (Two n)) (z : Pair n) :=
  ∑ j, x (.inl (z.1,j)) * x (.inr (j,z.2))

def productBill (b n l : ℕ) : ℝ := (n:ℝ)^2*l*(log (2*n*l))^b
def bits (n : ℕ) (η : ℝ) := ⌈log (2*n/η)/log 2⌉₊

/-- The independent finite-accuracy product theorem, used only at
the dyadic tolerances 2n / 2^l. There are no attention inputs here. -/
def Q19 (b : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n l : ℕ), 2 ≤ n → 2*(n:ℝ) < 2^l →
    ∃ (s : ℕ) (f : Data (Two n) → Data (Pair n)),
      (s:ℝ) ≤ C * productBill b n l ∧ Budget (balls n) f s 0 ∧
      ∀ x ∈ balls n, OpBound (f x - product x) (2*(n:ℝ)/2^l)

theorem bits_spec (hn : 2 ≤ n) (hp : 0 < η) (hu : η < 1) :
    2*(n:ℝ) < 2^bits n η ∧ 2*(n:ℝ)/2^bits n η ≤ η := by
  have h : 2*(n:ℝ)/η ≤ 2^bits n η := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    exact (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp (Nat.le_ceil _)
  rw [div_le_iff₀ hp] at h
  exact ⟨h.trans_lt (mul_lt_of_lt_one_right (by positivity) hu),
    (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm η])⟩

theorem theorem_3_2 (q : Q19 b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ η : ℝ, 0 < η → η < 1 →
      ∃ (c : Code (Two n) (Pair n)) (U : Set (Data (Two n))),
        IsOpen U ∧ balls n ⊆ U ∧ (∀ x ∈ U, c.RegularAt x) ∧ transCount c.program = 0 ∧
        (c.arithmeticCount:ℝ) ≤ C * productBill b n (bits n η) ∧
        ∀ x ∈ balls n, OpBound (c.value x - product x) η := by
  obtain ⟨C,hC,hq⟩ := q
  refine ⟨C,hC,?_⟩
  intro n hn η hp hu
  obtain ⟨hb,hle⟩ := bits_spec hn hp hu
  obtain ⟨s,f,hs,⟨c,hc,ht,hf⟩,he⟩ := hq _ _ hn hb
  refine ⟨c,_,c.program.isOpen_standardRegularAt,fun x hx => (hf x hx).1,
    fun x hx => hx,by omega,(Nat.cast_le.mpr hc).trans hs,?_⟩
  intro x hx
  rw [(hf x hx).2]
  exact ⟨hp.le,fun v => ((he x hx).2 v).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (he x hx).1 hle 2) (by positivity))⟩

end MatrixComplexity.AttentionPrecision
