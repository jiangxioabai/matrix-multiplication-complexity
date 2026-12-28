import MatrixComplexityLean.LogFormsReal
import MatrixComplexityLean.CacheFirstTrace
import MatrixComplexityLean.CacheSecondMean

/-! # The fixed-width transcendental obstruction (Appendix D.5) -/
noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates
open Functional Tame Set CircuitWork

variable {n N d k L s : ℕ} {a : Vec (Fin n)} {arb tc : Bool}
  {K : Type} [Field K] [Algebra ℝ K] {A : Chart (univ : Set Line) K}
  {D : Derivation ℝ K K} {θ : Scalar (Fin 1) →ₗ[ℚ] ℝ}

theorem ref_fixed (h : Variation A 0 θ D) : Fixed A D reference :=
  (Fixed.const A D 2).mul (h.coord 0)

theorem relative_independent (ha : ∀ j, 0 < a j)
    (hli : LinearIndependent ℚ a) :
    LinearIndependent ℚ (fun u : Triangle n => center (deltaScore a u.val.1 u.val.2)) := by
  obtain ⟨E,inst,alg,A,hA⟩ := MatrixComplexity.Functional.LogForms.real_prescribe isOpen_univ
    (convex_univ (𝕜:=ℝ) (E:=Line)).isPreconnected (mem_univ 0)
  obtain ⟨D,hD,hd⟩ := hA 0
  have H : Variation A 0 0 D := ⟨isOpen_univ,mem_univ _,hD,hd⟩
  have h₀ (i) := ((first_fixed_iff H ha i).mpr (fun j => rfl)).onDom
  apply quadratic_independence A (firstState (m:=1) a) reference h₀ (ref_fixed H).onDom
  intro i
  obtain ⟨θ,hi,hj⟩ := dual_coordinate (logit_independent 1 hli) (i,0)
  obtain ⟨D,hD,hd⟩ := hA θ
  have H : Variation A 0 θ D := ⟨isOpen_univ,mem_univ _,hD,hd⟩
  refine ⟨D,(ref_fixed H).stationary,?_,?_⟩
  · intro h
    exact one_ne_zero (hi.symm.trans ((first_fixed_iff H ha i).mp ⟨h₀ i,h⟩ 0))
  · intro j h
    exact ((first_fixed_iff H ha j).mpr fun u =>
      hj (j,u) (fun hu => h (congrArg Prod.fst hu))).stationary

theorem second_fixed (h : Variation A 0 θ D) (ha : ∀ j, n+1 < a j)
    (hf : ∀ j, Fixed A D (firstState (m:=1) a j)) (i : Fin n)
    (hy : Fixed A D (secondMean a i)) (j : Fin n) (hj : j ≤ i) :
    θ (center (deltaScore a i j)) = 0 := by
  let v := fun j : Fin n => fun x : Line =>
    if j ≤ i then firstState a j x - secondMean a i x else 0
  have hp (j) : Fixed A D (deltaScore a i j) := (hf i).mul ((ref_fixed h).sub (hf j))
  have hv (j) : Fixed A D (v j) := by
    by_cases hji : j ≤ i
    · simpa only [v,if_pos hji] using (hf j).sub hy
    · simpa only [v,if_neg hji] using Fixed.const A D 0
  have he (x : Line) :
      ∑ j, v j x * Real.exp (deltaScore a i j x) = secondMean a i x - reference x := by
    have hq : secondMean a i x * (1 + ∑ j, relative a i j x) =
        reference x + ∑ j, relative a i j x * firstState a j x :=
      div_mul_cancel₀ _ (rel_positive _ _ _).ne'
    have hh (j) : v j x * Real.exp (deltaScore a i j x) =
        relative a i j x * firstState a j x - secondMean a i x * relative a i j x := by
      unfold v relative
      split <;> ring
    simp only [hh,Finset.sum_sub_distrib,← Finset.mul_sum]
    linarith
  have hv₀ (j) : 0 ≤ v j 0 := by
    unfold v
    split
    · exact (sub_pos.mpr (second_sign ha i j)).le
    · exact le_rfl
  exact sign_test h _ _ hp hv (hy.sub (ref_fixed h)) he hv₀ j
    (by simpa only [v,if_pos hj] using sub_pos.mpr (second_sign ha i j))

/-- At least N(N−1)/2 exp or log gates, including for a single edit.
The instance is embedded in any positive width and uses only V₂ and V₃. -/
theorem depth_three_tc (hL : 3 ≤ L) (hd : 0 < d)
    (hk₀ : 0 < k) (hk : k ≤ N) (h : UpdateBound L k N d arb tc s) : N*(N-1) ≤ 2*s := by
  let n := N-1
  obtain ⟨a,ha,hli⟩ := large_independent n
  have hp (i) : 0 < a i := by linarith [ha i,Nat.cast_nonneg (α:=ℝ) n]
  let f : Fin d := ⟨0,hd⟩
  have hc := scalar_update (n:=n) h hk₀ hk (by unfold n; omega) f a
  have hh : Fintype.card (Triangle n) ≤ s := by
    apply count_independent_traces _ _ (relative_independent hp hli) _ hc
    intro K _ _ A D θ hθ hf u
    have h₂ : 2 ≤ L := by omega
    have hy (i) : Fixed A D (firstState (m:=1) a i) :=
      (hf (⟨1,h₂⟩,.inr i)).congr isOpen_univ (fun x _ => first_state_port h₂ f a x i)
    have hz (i) : Fixed A D (secondMean a i) :=
      ((hf (⟨2,hL⟩,.inr i)).sub (hy i)).congr isOpen_univ
        (fun x _ => by simp only [second_state_port hL,add_sub_cancel_left])
    exact second_fixed hθ ha hy _ (hz _) _ u.property
  have hN : N = n+1 := by unfold n; omega
  calc
    N*(N-1) = n*(n+1) := by rw [hN,Nat.add_sub_cancel,mul_comm]
    _ = 2*Fintype.card (Triangle n) := (triangle_card _).symm
    _ ≤ 2*s := Nat.mul_le_mul_left _ hh

end MatrixComplexity.TransformerCacheUpdates
