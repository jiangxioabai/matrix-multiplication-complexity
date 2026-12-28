import MatrixComplexityLean.CacheScalarInstance

/-! # Transcendental operations at depth two (Appendix D.4) -/
noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates
open Set Tame Functional CircuitWork

variable {n m N d L k s : ℕ} {arb tc : Bool} {a : Vec (Fin n)}
  {K : Type} [Field K] [Algebra ℝ K] {A : Chart (univ : Set (Vec (Fin m))) K}
  {D : Derivation ℝ K K} {θ : Scalar (Fin m) →ₗ[ℚ] ℝ}

theorem logit_independent (m : ℕ) (ha : LinearIndependent ℚ a) :
    LinearIndependent ℚ (fun u : Fin n × Fin m => center (logit a u.1 u.2)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro q hq u
  have e := congrFun hq (Pi.single u.2 1)
  simp only [Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,Rat.smul_def,center,
    shift_apply (mem_univ _),Pi.zero_apply,logit,mul_zero,sub_zero] at e
  have he : ∑ i, q (i,u.2) • a i = 0 := by
    simpa [Pi.single_apply,Rat.smul_def] using e
  exact Fintype.linearIndependent_iff.mp ha _ he u.1

theorem first_fixed_iff (h : Variation A 0 θ D) (ha : ∀ i, 0 < a i) (i : Fin n) :
    Fixed A D (firstState (m:=m) a i) ↔ ∀ j, θ (center (logit a i j)) = 0 := by
  have hp (j : Fin m) : Fixed A D (logit a i j) :=
    (Fixed.const A D (a i)).mul (h.coord j)
  constructor
  · intro hf j
    have hm : Fixed A D (firstMean (m:=m) a i) :=
      (hf.sub (.const A D (a i))).congr isOpen_univ (fun x _ => by simp [firstState])
    let v := fun j : Fin m => fun x : Vec (Fin m) => firstMean a i x - x j
    have hv (j) : Fixed A D (v j) := hm.sub (h.coord j)
    have hr := (Fixed.const A D (fixedNum a i)).sub (hm.mul (.const A D (fixedDen a i)))
    have he (x : Vec (Fin m)) :
        ∑ j, v j x * Real.exp (logit a i j x) = fixedNum a i - firstMean a i x * fixedDen a i := by
      have hq : firstMean a i x * (fixedDen a i + ∑ j, Real.exp (logit a i j x)) =
          fixedNum a i + ∑ j, x j * Real.exp (logit a i j x) :=
        div_mul_cancel₀ _ (firstMean_den _ _ _).ne'
      simp only [v,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
      linarith
    have hpos (j) : 0 < v j 0 := by simpa [v] using (mean_zero_pos (m:=m) ha i)
    exact sign_test h (logit a i) v hp hv hr he (fun j => (hpos j).le) j (hpos j)
  · intro ht
    have he (j : Fin m) := h.exp_fixed (hp j) (ht j)
    exact (Fixed.const A D (a i)).add
      (((Fixed.const A D (fixedNum a i)).add (Fixed.total (fun j => (h.coord j).mul (he j)))).div
        ((Fixed.const A D (fixedDen a i)).add (Fixed.total he))
        (fun x _ => (firstMean_den _ _ x).ne') univ_nonempty)

theorem first_state_port (hL : 2 ≤ L) (f : Fin d) (a : Vec (Fin n)) (x : Vec (Fin m)) (i : Fin n) :
    statePort (L:=L) f a x (⟨1,hL⟩,.inr i) = firstState a i x := scalar_first f a x i

theorem depth_two_tc (hL : 2 ≤ L) (hd : 0 < d)
    (hk : k ≤ N) (hm : m ≤ k) (hn : m+n = N) (h : UpdateBound L k N d arb tc s) :
    n*m ≤ s := by
  obtain ⟨a,ha,hli⟩ := large_independent n
  have hp (i) : 0 < a i := by linarith [ha i,Nat.cast_nonneg (α:=ℝ) n]
  let f : Fin d := ⟨0,hd⟩
  have hc := scalar_update h hm hk hn f a
  rw [← Fintype.card_fin n,← Fintype.card_fin m,← Fintype.card_prod]
  apply count_independent_traces _ _ (logit_independent m hli) _ hc
  intro K _ _ A D θ hθ hf u
  apply (first_fixed_iff hθ hp u.1).mp _ u.2
  exact (hf (⟨1,hL⟩,.inr u.1)).congr isOpen_univ (fun x _ => first_state_port hL f a x u.1)

end MatrixComplexity.TransformerCacheUpdates
