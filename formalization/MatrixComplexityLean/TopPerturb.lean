import MatrixComplexityLean.TopHankel

/-! # Simultaneously resolving all ties without divisions -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


open ArithmeticFormula

variable {C k c r : ℕ}

def scaleCost (C n : ℕ) := 20 * (fast C n + n + 1)

theorem separating_scale (hp : FastPowerSums C) (hd : FastHankel C)
    (hk : 0 < k) (hm : k ≤ Fintype.card I) :
    ∃ a b : Data I → ℝ, ScalarCost a (scaleCost C (Fintype.card I)) ∧
      ScalarCost b (scaleCost C (Fintype.card I)) ∧
      ∀ z, distinct z = k → 0 < a z ∧ 0 < b z ∧
        ∀ i j, z i ≠ z j → a z < |z i-z j| * b z := by
  obtain ⟨r,hr,he⟩ := moment_circuit hp hd hk hm
  let a (z : Data I) := r z true * r z false
  let e (z : Data I) := mag z k * r z false ^ 2
  have ha := scalar_mul (hr.view (fun _ : Unit => true)) (hr.view (fun _ : Unit => false))
  have hb := scalar_mul (mag_cost k) (scalar_pow (hr.view (fun _ : Unit => false)) 2)
  refine ⟨a,fun z => 2*(a z+e z),ha.mono (by unfold scaleCost; omega),
    (scalar_mul (scalar_const 2) (scalar_add ha hb)).mono (by unfold scaleCost; omega),?_⟩
  intro z hz
  obtain ⟨h,hn,_⟩ := he z
  have hr2 := sq_pos_of_ne_zero (hn hz.ge)
  have hm' := gap_bound z
  rw [hz] at hm'
  have he' : a z = (moments z k).det * r z false ^ 2 := by unfold a; rw [h]; ring
  have h1 := he'.symm ▸ mul_pos hm'.1 hr2
  have h2 : 0 < e z := mul_pos (mag_pos z k) hr2
  refine ⟨h1,by dsimp only; positivity,fun i j hne => ratio_bound h1 h2.le ?_⟩
  rw [he',show e z = _ from rfl]
  exact (mul_le_mul_of_nonneg_right (hm'.2 i j hne) hr2.le).trans_eq (mul_assoc ..)

def penalty (j : Fin c) : ℝ := (j.val:ℝ)/c

theorem penalty_bounds (j : Fin c) : 0 ≤ penalty j ∧ penalty j < 1 := by
  have h : 0 < (c:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  exact ⟨by unfold penalty; positivity, (div_lt_one h).mpr (by exact_mod_cast j.isLt)⟩

def adjusted (a b : Data (Fin r × Fin c) → ℝ) (z : Data (Fin r × Fin c)) (p : Fin r × Fin c) :=
  z p * b z - penalty p.2 * a z

theorem adjusted_wins {z : Data (Fin r × Fin c)} {a b : Data (Fin r × Fin c) → ℝ}
    (ha : 0 < a z) (hb : 0 < b z)
    (h : ∀ i j, z i ≠ z j → a z < |z i-z j| * b z)
    (i : Fin r) (u v : Fin c) (hu : leads (fun j => z (i,j)) u v) (hne : u ≠ v) :
    adjusted a b z (i,v) < adjusted a b z (i,u) := by
  unfold adjusted
  rcases hu.1.eq_or_lt with he|ht
  · have hl := (hu.2 he).lt_of_ne hne
    have hc : 0 < (c:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt u.isLt
    have hpen : penalty u < penalty v := (div_lt_div_iff_of_pos_right hc).mpr
      (by exact_mod_cast (show u.val < v.val from hl))
    dsimp only at he ⊢
    rw [he]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_right hpen ha) _
  · have he := h (i,u) (i,v) ht.ne'
    rw [abs_of_pos (sub_pos.mpr ht)] at he
    dsimp only
    nlinarith [(penalty_bounds u).2,(penalty_bounds v).1]

theorem fix_ties (hp : FastPowerSums C) (hd : FastHankel C)
    [NeZero c] (hk : 0 < k) (hm : k ≤ r*c) :
    ∃ g : Data (Fin r × Fin c) → Data (Fin r × Fin c), DF g (3*scaleCost C (r*c)) ∧
      ∀ z, distinct z = k → (∀ i, Function.Injective (fun j => g z (i,j))) ∧
        ∀ i, best (fun j => g z (i,j)) = best (fun j => z (i,j)) := by
  obtain ⟨a,b,ha,hb,h⟩ := separating_scale (I := Fin r × Fin c) hp hd hk (by simpa)
  refine ⟨adjusted a b,?_,?_⟩
  · let p (q : Fin r × Fin c) : Formula ((Fin r × Fin c) ⊕ (Unit ⊕ Unit)) :=
      .binary .sub (.binary .mul (.read (.inl q)) (.read (.inr (.inr ()))))
        (.binary .mul (.scalar (penalty q.2)) (.read (.inr (.inl ()))))
    apply ((ha.pair hb).keepInputs.thenDo (df_formula p)).mono
    simp [p,Formula.operations,scaleCost]
    <;> omega
  intro z hz
  obtain ⟨h1,h2,h3⟩ := h z hz
  constructor
  · intro i u v he
    by_contra hn
    rcases leads_total (fun j => z (i,j)) u v with hu|hv
    · exact (adjusted_wins h1 h2 h3 i u v hu hn).ne' he
    · exact (adjusted_wins h1 h2 h3 i v u hv (Ne.symm hn)).ne he
  intro i
  apply (best_iff ..).mpr
  intro j
  by_cases he : best (fun j => z (i,j)) = j
  · rw [he]; exact ⟨le_rfl,fun _ => le_rfl⟩
  have hu := adjusted_wins h1 h2 h3 i _ j (best_spec (fun j => z (i,j)) j) he
  exact ⟨hu.le,fun e => (hu.ne e).elim⟩

end MatrixComplexity.BatchedTop1
