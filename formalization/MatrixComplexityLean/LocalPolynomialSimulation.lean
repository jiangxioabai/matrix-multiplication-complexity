import MatrixComplexityLean.CircuitFiniteOperations
import MatrixComplexityLean.PolynomialAttentionJetSemantics
import MatrixComplexityLean.PolynomialAttentionJetCircuitEmitter

/-!
# Global polynomial simulation from one regular neighborhood

Line degree is a convenient invariant for the polynomial target. The
proof takes a program for the normalized local function only after the
desired polynomial output has been recovered on a neighborhood.
-/

noncomputable section

namespace MatrixComplexity.CircuitWork

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler
open ExactPolynomialAttention.JetCircuit
open Filter Set Polynomial
open scoped Topology

variable {I J K : Type*} {D E s : ℕ} {f g : Data I → ℝ}

/-- Every affine line gives a polynomial of uniformly bounded degree. -/
def LineDegree (f : Data I → ℝ) (D : ℕ) : Prop :=
  ∀ b x, ∃ p : Polynomial ℝ, p.natDegree ≤ D ∧ ∀ t, f (line b x t) = p.eval t

theorem LineDegree.mono (hf : LineDegree f D) (h : D ≤ E) : LineDegree f E := by
  intro b x
  obtain ⟨p, hp, hv⟩ := hf b x
  exact ⟨p, hp.trans h, hv⟩

theorem LineDegree.const (a : ℝ) : LineDegree (fun _ : Data I => a) 0 :=
  fun _ _ => ⟨C a, by simp, by simp⟩

theorem LineDegree.coord (i : I) : LineDegree (fun x => x i) 1 := by
  intro b x
  exact ⟨C (b i) + C (x i)*X, natDegree_add_le_of_degree_le (by simp)
      (natDegree_mul_le.trans (by simp)), by simp [line]⟩

theorem LineDegree.mul (hf : LineDegree f D) (hg : LineDegree g E) :
    LineDegree (fun x => f x * g x) (D+E) := by
  intro b x
  obtain ⟨p, hp, hv⟩ := hf b x
  obtain ⟨q, hq, hw⟩ := hg b x
  exact ⟨p*q, natDegree_mul_le_of_le hp hq, by simp [hv, hw]⟩

theorem LineDegree.pow (hf : LineDegree f D) (k : ℕ) :
    LineDegree (fun x => f x ^ k) (k*D) := by
  intro b x
  obtain ⟨p, hp, hv⟩ := hf b x
  exact ⟨p^k, natDegree_pow_le.trans (Nat.mul_le_mul_left _ hp), by simp [hv]⟩

theorem LineDegree.total (S : Finset K) (F : K → Data I → ℝ) (h : ∀ k ∈ S, LineDegree (F k) D) :
    LineDegree (fun x => ∑ k ∈ S, F k x) D := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (LineDegree.const (I := I) 0).mono (Nat.zero_le D)
  | @insert k S hk ih =>
    intro b x
    obtain ⟨p, hp, hv⟩ := h k (Finset.mem_insert_self _ _) b x
    obtain ⟨q, hq, hw⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) b x
    refine ⟨p+q, (natDegree_add_le _ _).trans (max_le hp hq), ?_⟩
    intro t
    simp only at hw ⊢
    rw [Finset.sum_insert hk, hv, hw, eval_add]

theorem line_translate_one (b z : Data I) :
    line b (fun i => z i - b i) 1 = z := by funext i; simp [line]

/-- Lemma 3.3 with explicit input, output and per-gate overheads. -/
theorem local_polynomial_simulation [Fintype I] [Fintype J]
    {U : Set (Data I)} {F : Data I → Data J} (b : Data I) (hu : U ∈ 𝓝 b)
    (hF : EAC U F s) (hdeg : ∀ j, LineDegree (fun z => F z j) D) :
    DF F (Fintype.card I + jetCost D * s + Fintype.card J * (D+1)) := by
  obtain ⟨c, hc, _, hv⟩ := hF
  obtain ⟨P, hP⟩ := exists_source_of_standardRegularAt c.program b (hv b (mem_of_mem_nhds hu)).1
  have hreg : P.toProgram.StandardRegularAt b := by rw [hP]; exact (hv b (mem_of_mem_nhds hu)).1
  obtain ⟨outer, hcost, hdf, houter⟩ := df_translate b
  let d := compileOn D outer id b P
  obtain ⟨_, he, hw, hfree⟩ := compileOn_spec D outer id b P
  let G := fun (z : Data I) (p : J × Fin (D+1)) => evaluate D b (fun i => z i - b i) P (c.port p.1) p.2
  have hG : DF G (Fintype.card I + jetCost D * s) := by
    apply df_code (c := d.view (fun p : J × Fin (D+1) => .inr (c.port p.1,p.2)))
    · exact hfree.mpr (hdf rfl)
    · intro z
      funext p
      simp only [Code.value_view, d, he, (houter z trivial).2, id_eq]
      rfl
    · rw [Code.arithmeticCount_view, show d.arithmeticCount = _ from hw]
      apply Nat.add_le_add hcost
      refine (emittedOperations_le _ _ _).trans (Nat.mul_le_mul_left _ ?_)
      rw [hP]
      exact hc
  have hsum := df_total (fun (j : J) (k : Fin (D+1)) => (j,k))
  rw [Fintype.card_fin] at hsum
  apply (hG.thenDo hsum).congr
  intro z j
  let x := fun i => z i - b i
  obtain ⟨p, hp, heval⟩ := hdeg j b x
  have ht : Tendsto (line b x) (𝓝 0) (𝓝 b) := by
    simpa using (line_continuous b x).continuousAt (x := 0) |>.tendsto
  have hlocal : (fun t => P.toProgram.eval (line b x t) (c.port j)) =ᶠ[𝓝 (0 : ℝ)] fun t => p.eval t := by
    filter_upwards [ht hu] with t hut
    rw [hP, ← heval]
    exact congrFun (hv _ hut).2 j
  change (∑ k, evaluate D b x P (c.port j) k) = F z j
  rw [sum_evaluate_local_polynomial _ _ _ hreg _ p hp hlocal, ← heval]
  simp only [x, line_translate_one]

end MatrixComplexity.CircuitWork
