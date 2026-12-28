import MatrixComplexityLean.RectangularCircuitExponent

/-!
# The multiplication exponent in terms of finite minimum work

The rank exponent has the same value as the infimum of the ordinary
big-O exponents of optimal real division-free programs. In particular,
there is no assumption that an algorithm attains the infimum without
positive slack.
-/

noncomputable section
namespace MatrixComplexity.DeltaRule
open BilinearAlgorithms Filter Set MatrixProductVerification.AnalyticRank

def productWorkSet (m k p : ℕ) : Set ℕ :=
  {w | ∃ (n : ℕ) (P : ArithmeticCircuits.MatrixProgram ℝ m k p n)
      (out : Fin m → Fin p → Fin n), P.arithmeticCost = w ∧
        ∀ (A : Mat m k ℝ) (B : Mat k p ℝ) i j,
          P.eval (RingHom.id ℝ) (fun x => A x.1 x.2) (fun y => B y.1 y.2) (out i j) = (A * B) i j}

def minimumProductWork (m k p : ℕ) : ℕ := sInf (productWorkSet m k p)

theorem rectangularProductWork_nonempty {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    (productWorkSet N ⌈(N : ℝ) ^ a⌉₊ N).Nonempty := by
  obtain ⟨s,r,hs,⟨D⟩,_⟩ := exists_rectangularRankBase ha zero_lt_one
  obtain ⟨n,P,out,hfree,_,_,hcorrect⟩ :=
    RectangularRankPowerProgram.exists_program D hs ha (Nat.le_ceil _) N
  obtain ⟨Q,_,heval⟩ := P.exists_arithmeticProgram hfree
  refine ⟨_,n,Q,fun i j => out (i,j),rfl,?_⟩
  intro A B i j
  rw [heval]
  exact hcorrect (Sum.elim (fun x => A x.1 x.2) (fun y => B y.1 y.2)) i j

theorem rectangularProductWork_mem {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    minimumProductWork N ⌈(N : ℝ) ^ a⌉₊ N ∈ productWorkSet N ⌈(N : ℝ) ^ a⌉₊ N :=
  csInf_mem (rectangularProductWork_nonempty ha N)

def multiplicationExponent (a : ℝ) : ℝ :=
  sInf {τ : ℝ | ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    (minimumProductWork N ⌈(N : ℝ) ^ a⌉₊ N : ℝ) ≤ C * (N : ℝ) ^ τ}

theorem minimumProductWork_upper {a : ℝ} (ha : 0 ≤ a) :
    AsymptoticCosts.Admissible (fun N => (minimumProductWork N ⌈(N : ℝ) ^ a⌉₊ N : ℝ))
      (rectangularRankExponent a) := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := rectangularWorkAdmissible_rankExponent ha ε hε
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with N hN
  obtain ⟨n,P,out,hw,hp⟩ := hN
  have hmin : minimumProductWork N ⌈(N : ℝ) ^ a⌉₊ N ≤ P.arithmeticCost :=
    csInf_le (OrderBot.bddBelow _) ⟨n,P,out,rfl,hp⟩
  exact (Nat.cast_le.mpr hmin).trans hw

theorem multiplicationExponent_eq_rankExponent {a : ℝ} (ha : 0 ≤ a) :
    multiplicationExponent a = rectangularRankExponent a := by
  let B := {τ : ℝ | ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    (minimumProductWork N ⌈(N : ℝ) ^ a⌉₊ N : ℝ) ≤ C * (N : ℝ) ^ τ}
  have hlow (τ : ℝ) (hτ : τ ∈ B) : rectangularRankExponent a ≤ τ := by
    obtain ⟨C,hC,hwork⟩ := hτ
    have hw : RectangularWorkAdmissible a τ := by
      intro ε hε
      refine ⟨C,hC,?_⟩
      filter_upwards [hwork,eventually_ge_atTop (1 : ℕ)] with N hN hn
      obtain ⟨n,P,out,hc,hp⟩ := rectangularProductWork_mem ha N
      refine ⟨n,P,out,?_,hp⟩
      rw [hc]
      exact hN.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
          (le_add_of_nonneg_right hε.le)) hC.le)
    exact csInf_le ⟨0,fun _ h => rectangularRankAdmissible_nonneg h⟩ hw.to_rank
  change sInf B = _
  have hu (ε : ℝ) (hε : 0 < ε) : rectangularRankExponent a + ε ∈ B :=
    minimumProductWork_upper ha ε hε
  apply le_antisymm
  · by_contra! h
    have hle := csInf_le (show BddBelow B from ⟨_,hlow⟩) (hu _ (half_pos (sub_pos.mpr h)))
    linarith
  · exact le_csInf ⟨_,hu 1 zero_lt_one⟩ hlow

end MatrixComplexity.DeltaRule
