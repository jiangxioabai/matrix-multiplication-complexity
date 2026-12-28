import MatrixComplexityLean.MemoryCover
import MatrixComplexityLean.MemoryCollisions

/-! # Projection amplification at finite sizes -/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention

open CircuitWork ArithmeticInputCode MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler
open Set

variable {n d q : ℕ}

open CircuitWork DeltaRule

variable {m r k h : ℕ}

def repetitions (h : ℕ) := ⌈6 * Real.log (2*(h:ℝ)^2)⌉₊

theorem enough_translates (hh : 0 < h) {e : ℕ} (he : h^2 ≤ 6*e) (hle : e ≤ h*h) :
    ((h*h:ℕ):ℝ) * (1 - (e:ℝ)/(h*h:ℕ))^(repetitions h) < 1 := by
  have hp : 0 < (h:ℝ) := by positivity
  have hu : (e:ℝ) ≤ (h:ℝ)^2 := by rw [pow_two]; exact_mod_cast hle
  have hl : (h:ℝ)^2 ≤ 6*(e:ℝ) := by exact_mod_cast he
  have hn : 0 ≤ 1-(e:ℝ)/(h:ℝ)^2 := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hu)
  have hv : 1-(e:ℝ)/(h:ℝ)^2 ≤ Real.exp (-1/6) := by
    apply le_trans _ (Real.add_one_le_exp _)
    have hh' : 1/6 ≤ (e:ℝ)/(h:ℝ)^2 :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  rw [Nat.cast_mul,← pow_two]
  calc
    _ ≤ (h:ℝ)^2 * Real.exp (-1/6)^repetitions h :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hv _) (sq_nonneg _)
    _ ≤ (h:ℝ)^2 * Real.exp (-Real.log (2*(h:ℝ)^2)) := by
      rw [← Real.exp_nat_mul]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Real.exp_le_exp.mpr
      have := Nat.le_ceil (6*Real.log (2*(h:ℝ)^2))
      unfold repetitions
      linarith
    _ < 1 := by
      rw [Real.exp_neg,Real.exp_log (by positivity)]
      field_simp
      <;> norm_num

theorem crossed_injective {I K F : Type} {p : F → I × K} (hp : Function.Injective p) :
    Function.Injective (crossed p) := by
  intro e f he
  simp only [crossed,Prod.ext_iff] at he
  exact Prod.ext (hp (Prod.ext he.1.1 he.2.1)) (hp (Prod.ext he.2.2 he.1.2))

theorem amplify_class {F : Type} [Fintype F] (p : F → Fin n × Fin m)
    (hp : Function.Injective p) (hc : Fintype.card F = h) (hh : 0 < h)
    (hb : ∀ i j, deg (fun x => (p x).1) i * deg (fun x => (p x).2) j ≤ 2*h)
    (ha : Access (Fin d) (Fin r) p) : rectRank h (d^2) h ≤ repetitions h * r^2 := by
  letI : NeZero h := ⟨hh.ne'⟩
  have hl (i : Fin n × Fin m) : deg (fun x => (crossed p x).1) i ≤ 2*h :=
    (pair_deg (fun x => (p x).1) (fun x => (p x).2) i).trans_le (hb _ _)
  have hr (j : Fin m × Fin n) : deg (fun x => (crossed p x).2) j ≤ 2*h :=
    (pair_deg (fun x => (p x).2) (fun x => (p x).1) j).trans_le
      ((Nat.mul_comm _ _).trans_le (hb _ _))
  obtain ⟨l,he⟩ := many_labels h hh (crossed p) (crossed_injective hp)
    (by simp [hc,pow_two]) hl hr
  let E := Finset.univ.image (labelPair (crossed p) l)
  have hh' : Access (Fin d × Fin d) (Fin r × Fin r) (labelPair (crossed p) l) :=
    ha.square.merge l.1 l.2
  have hc' : E.card ≤ h*h := by simpa using (Finset.card_le_univ E)
  have hu := dense_access _ hh' E (fun x hx => by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨a,rfl⟩) (enough_translates hh he hc')
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using hu

/-- Theorem 4.3, also allowing any smaller prescribed positive dimension
k. The input decomposition need not be minimal. -/
theorem projection_amplification (W : Submodule ℝ (Fin n × Fin m → ℝ))
    (hk : 0 < k) (hdim : k ≤ Module.finrank ℝ W)
    (D : CoefficientDecomposition (projectedCoefficients
      (rectangularCoefficients (I := Fin n) (J := Fin d) (K := Fin m)) W) (Fin r)) :
    ∃ h, 0 < h ∧ k ≤ (1+Nat.log 2 m)*h ∧ h ≤ k ∧
      rectRank h (d^2) h ≤ repetitions h * r^2 := by
  obtain ⟨E,hE,ha⟩ := access_pivots W hdim D
  obtain ⟨S,hS,hb⟩ := bucket (fun e : ↥E => e.val) Subtype.val_injective
  rw [Fintype.card_coe,hE,Fintype.card_fin] at hS
  have hpos : 0 < S.card := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hS; omega)
  refine ⟨S.card,hpos,hS,by simpa [hE] using Finset.card_le_univ S,?_⟩
  exact amplify_class (fun x : ↥S => x.val.val) (Subtype.val_injective.comp Subtype.val_injective)
    (Fintype.card_coe _) hpos hb (ha.restrict (fun x : ↥S => x.val))

end MatrixComplexity.MemoryRecomputationAttention
