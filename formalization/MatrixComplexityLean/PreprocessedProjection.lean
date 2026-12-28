import MatrixComplexityLean.ExponentialReadout
import MatrixComplexityLean.PreprocessedQueryLine

/-!
# The rational projection for every nonconstant value vector

An alternative proof of (7). An algebraic derivation annihilating the
trace and the query coordinates leaves the actual answer stationary.
The one-dimensional exponential calculation from Lemma 3.1 then forces
the value assigned to each score to be the same within each row.
Rational linear separation gives the full projection on the ball.
-/

noncomputable section

namespace MatrixComplexity.PreprocessedAttention

open Functional MatrixProductVerification.ReverseCompiler Set
open scoped Matrix

variable {b n d s : ℕ}

abbrev QPort (b d : ℕ) := Fin b × Fin (d + 1)
abbrev Query (b d : ℕ) := QPort b d → ℝ
abbrev Keys (n d : ℕ) := KeySpace (n + 1) d

def queries (x : Query b d) : QueryMatrix b (d+1) := fun i j => x (i,j)
def answer (b : ℕ) (k : Keys n d) (v : Fin (n+1) → ℝ) (x : Query b d) : Fin b → ℝ :=
  exactBatchedAttention (queries x) (keyMatrix k) v
def absoluteScore (k : Keys n d) (i : Fin b) (j : Fin (n+1)) (x : Query b d) : ℝ :=
  (queries x * (keyMatrix k)ᵀ) i j
def differences (b : ℕ) (k : Keys n d) (x : Query b d) (o : Fin b × Fin n) : ℝ :=
  (queries x * referenceKeyDifferences (keyMatrix k)) o.1 o.2

variable {U : Set (Query b d)} {x₀ : Query b d} {k : Keys n d} {v : Fin (n+1) → ℝ}
  {F : Type} [Field F] [Algebra ℝ F]
  {A : Chart U F} {D : Derivation ℝ F F} {θ : Scalar (QPort b d) →ₗ[ℚ] ℝ}

theorem absoluteScore_fixed (h : Variation A x₀ θ D) (k : Keys n d) (i : Fin b)
    (j : Fin (n+1)) : Fixed A D (absoluteScore k i j) := by
  unfold absoluteScore
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  exact Fixed.total fun a => (h.coord (i,a)).mul (Fixed.const A D (k (j,a)))

theorem answer_ratio (k : Keys n d) (v : Fin (n+1) → ℝ) (x : Query b d) (i : Fin b) :
    answer b k v x i = (∑ j, v j * Real.exp (absoluteScore k i j x)) /
      ∑ j, Real.exp (absoluteScore k i j x) := by
  unfold answer exactBatchedAttention absoluteScore
  rw [normalizedValue_eq_ratio]
  simp only [mul_comm]

theorem constant_score_variation (h : Variation A x₀ θ D) (i : Fin b)
    (hk : GenericPreprocessedKeys k) (hv : ∃ j l, v j ≠ v l)
    (hf : Fixed A D (fun x => answer b k v x i)) :
    ∀ j l, θ (shift U x₀ (absoluteScore k i j)) = θ (shift U x₀ (absoluteScore k i l)) := by
  have hzero := h.normalized_relation hf (fun j _ => v j) (absoluteScore k i)
    (fun j => Fixed.const _ _ _) (absoluteScore_fixed h k i) (fun x _ => answer_ratio k v x i)
  let q := queries x₀
  let line (t : ℝ) : Query b d := fun p => firstQueryLine q i t p.1 p.2
  have hs : Continuous line := by
    apply continuous_pi
    intro p
    simp only [line,firstQueryLine,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  have h0 : line 0 = x₀ := by funext p; simp [line,firstQueryLine,q,queries]
  apply constant_relation_centered_exponentials (firstKeyFrequency k) (rowAmplitude q k i) v
    (fun j => θ (shift U x₀ (absoluteScore k i j))) (h.isOpen.preimage hs)
    ⟨0,show line 0 ∈ U from h0.symm ▸ h.mem⟩ (fun _ => Real.exp_pos _) hv hk.2
  intro t ht
  have hl (j : Fin (n+1)) : Real.exp (absoluteScore k i j (line t)) =
      rowAmplitude q k i j * Real.exp (firstKeyFrequency k j * t) :=
    queryLine_exponential_weight q k i j t
  have hz := hzero (line t) ht
  simp_rw [answer_ratio,hl] at hz
  exact hz

theorem differences_in_trace (ho : IsOpen U)
    (hc : IsPreconnected U) (hx : x₀ ∈ U)
    (hk : GenericPreprocessedKeys k) (hv : ∃ j l, v j ≠ v l)
    (P : Source (QPort b d) s) (out : Fin b → Fin s)
    (hr : ∀ x ∈ U, P.toProgram.StandardRegularAt x)
    (he : ∀ x ∈ U, ∀ i, P.toProgram.eval x (out i) = answer b k v x i) (o : Fin b × Fin n) :
    shift U x₀ (fun x => differences b k x o) ∈
      Submodule.span ℚ (range (fun i => shift U x₀ (sourceTrace P id i))) := by
  apply project_of_stationary ho hc hx P hr (out o.1)
  intro K _ _ B δ φ h hf
  have hstat : Fixed B δ (fun x => answer b k v x o.1) := hf.congr ho (fun x hx => he x hx _)
  have hh := constant_score_variation h o.1 hk hv hstat o.2.succ 0
  rw [show (fun x => differences b k x o) = fun x =>
      absoluteScore k o.1 o.2.succ x - absoluteScore k o.1 0 x from
      funext fun x => referenceKeyDifferences_scores (queries x) (keyMatrix k) _ _,
    shift_sub,map_sub,sub_eq_zero]
  exact hh

/-- Equation (7) with a single rational matrix, uniform in the query. -/
theorem differences_projection (ho : IsOpen U)
    (hc : IsPreconnected U) (hx : x₀ ∈ U)
    (hk : GenericPreprocessedKeys k) (hv : ∃ j l, v j ≠ v l)
    (P : Source (QPort b d) s) (out : Fin b → Fin s)
    (hr : ∀ x ∈ U, P.toProgram.StandardRegularAt x)
    (he : ∀ x ∈ U, ∀ i, P.toProgram.eval x (out i) = answer b k v x i) :
    ∃ B : (Fin b × Fin n) → Fin (expLogTracePorts P).length → ℚ,
      ∀ x ∈ U, ∀ o, differences b k x o - differences b k x₀ o =
        ∑ i, (B o i:ℝ)*(sourceTrace P id i x - sourceTrace P id i x₀) := by
  choose B hB using fun o => projection_of_mem (sourceTrace P id)
    (differences_in_trace ho hc hx hk hv P out hr he o)
  exact ⟨B,fun x hx o => hB o x hx⟩

end MatrixComplexity.PreprocessedAttention
