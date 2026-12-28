import MatrixComplexityLean.CacheTranscendence

/-! # Rational independence of the causal quadratic logit differences -/
noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates
open Functional Set Filter CircuitWork Module

variable {X K : Type} [Fintype X] [Field K] [Algebra ℝ K] {n : ℕ}

abbrev Triangle (n : ℕ) := {u : Fin n × Fin n // u.2 ≤ u.1}

theorem triangle_card (n : ℕ) : 2 * Fintype.card (Triangle n) = n*(n+1) := by
  let e : Triangle n ≃ (Σ i : Fin n, {j : Fin n // j ≤ i}) :=
    ⟨fun u => ⟨u.val.1,u.val.2,u.property⟩,fun v => ⟨(v.1,v.2.val),v.2.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  have h (i : Fin n) : Fintype.card {j : Fin n // j ≤ i} = i.val+1 := by
    rw [Fintype.card_subtype]
    exact (show Finset.univ.filter (fun j => j ≤ i) = Finset.Iic i by ext; simp) ▸ Fin.card_Iic i
  rw [Fintype.card_congr e,Fintype.card_sigma]
  simp only [h,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i)]
  have hu := Finset.sum_range_id_mul_two n
  rw [mul_add,mul_comm 2]
  rw [hu]
  cases n <;> simp <;> ring

/-- An algebraic derivative singles out each hidden state. Two such
derivatives recover the coefficient of each unordered pair, counting
a diagonal term twice. -/
private theorem pair_test (y : Fin n → K) (b : K)
    (hd : ∀ i, ∃ D : Derivation ℝ K K, D b = 0 ∧ D (y i) ≠ 0 ∧ ∀ j, j ≠ i → D (y j) = 0)
    (q : Triangle n → ℝ) (c : ℝ)
    (he : ∑ u, algebraMap ℝ K (q u) * (y u.val.1 * (b - y u.val.2)) = algebraMap ℝ K c)
    (t : Triangle n) : q t = 0 := by
  let i := t.val.1
  let j := t.val.2
  obtain ⟨D,db,di,do'⟩ := hd i
  obtain ⟨E,eb,ej,eo⟩ := hd j
  let F (u : Triangle n) :=
    (if u.val.1 = i then y u.val.2 - b else 0) +
    (if u.val.2 = i then y u.val.1 else 0)
  have hD (u : Triangle n) :
      D (algebraMap ℝ K (q u) * (y u.val.1 * (b - y u.val.2))) =
      (-D (y i)) * (algebraMap ℝ K (q u) * F u) := by
    simp only [D.leibniz,D.map_sub,D.map_algebraMap,smul_eq_mul,db,F]
    have hx (j) : D (y j) = if j = i then D (y i) else 0 := by
      split
      · congr 2
      · exact do' _ ‹_›
    rw [hx u.val.2,hx u.val.1]
    split <;> split <;> ring
  have h₁ : ∑ u, algebraMap ℝ K (q u) * F u = 0 := by
    apply (mul_eq_zero.mp (show -D (y i) * ∑ u, algebraMap ℝ K (q u) * F u = 0 from ?_)).resolve_left
      (neg_ne_zero.mpr di)
    rw [Finset.mul_sum]
    simp_rw [← hD]
    rw [← map_sum,he,D.map_algebraMap]
  have hE (u : Triangle n) (hu : u ≠ t) : E (F u) = 0 := by
    have ex : u.val.1 = i → u.val.2 ≠ j :=
      fun h₁ h₂ => hu (Subtype.ext (Prod.ext h₁ h₂))
    have ey : u.val.2 = i → u.val.1 ≠ j := by
      have h₁ := u.property
      have h₂ : j ≤ i := t.property
      intro a b'
      exact hu (Subtype.ext (Prod.ext (by omega) (by omega)))
    unfold F
    rw [map_add]
    split
    · rename_i hx
      rw [E.map_sub,eo _ (ex hx),eb]
      split
      · rename_i hy; rw [eo _ (ey hy)]; simp
      · simp
    · rw [map_zero,zero_add]
      split
      · rename_i hy; exact eo _ (ey hy)
      · exact map_zero _
  have hne : E (F t) ≠ 0 := by
    change E ((if i = i then y j - b else 0) + if j = i then y i else 0) ≠ 0
    simp only [if_true,map_add,E.map_sub,eb,sub_zero]
    by_cases h : j = i
    · have h' : y i = y j := congrArg y h.symm
      rw [if_pos h,h',← two_mul]
      exact mul_ne_zero (by
        have H := (algebraMap ℝ K).injective.ne (by norm_num : (2:ℝ) ≠ 0)
        rw [map_ofNat,map_zero] at H
        exact H) ej
    · simpa [h]
  have h₂ := congrArg E h₁
  rw [map_sum,map_zero,Finset.sum_eq_single t] at h₂
  · simp only [E.leibniz,E.map_algebraMap,smul_zero,add_zero,smul_eq_mul,mul_zero] at h₂
    exact (algebraMap ℝ K).injective (by rw [map_zero]; exact (mul_eq_zero.mp h₂).resolve_right hne)
  · intro u _ hu
    simp [E.leibniz,hE u hu,E.map_algebraMap]
  · simp

theorem quadratic_independence (A : Chart (univ : Set (Data X)) K)
    (h : Fin n → Scalar X) (b : Scalar X) (ha : ∀ i, On univ (h i)) (hb : On univ b)
    (hd : ∀ i, ∃ D : Derivation ℝ K K, D (A.val b) = 0 ∧ D (A.val (h i)) ≠ 0 ∧
      ∀ j, j ≠ i → D (A.val (h j)) = 0) :
    LinearIndependent ℚ (fun u : Triangle n => center (fun x => h u.val.1 x * (b x - h u.val.2 x))) := by
  apply Fintype.linearIndependent_iff.mpr
  intro q hq t
  let p (u : Triangle n) (x : Data X) := h u.val.1 x * (b x - h u.val.2 x)
  let c := ∑ u, (q u : ℝ) * p u 0
  let z (u : Triangle n) (x : Data X) := (q u:ℝ) * p u x
  have hz (u) : On univ (z u) := (on_const _).mul ((ha u.val.1).mul (hb.sub (ha u.val.2)))
  have he : A.val (fun x => ∑ u, z u x) = A.val (fun _ => c) := by
    have hs : On univ (fun x => ∑ u, z u x) :=
      fun x hx => Finset.analyticAt_fun_sum _ fun i _ => hz i x hx
    apply (A.eq_iff hs (on_const _)).mpr
    intro x hx
    have e := congrFun hq x
    simp only [Finset.sum_apply,Pi.smul_apply,Rat.smul_def,Pi.zero_apply,center,
      shift_apply hx,mul_sub,Finset.sum_sub_distrib,sub_eq_zero] at e
    simpa only [z,p,c,mul_sub,Finset.sum_sub_distrib] using e
  rw [A.total hz,A.const] at he
  have he' (u) : A.val (z u) = algebraMap ℝ K (q u:ℝ) *
      (A.val (h u.val.1) * (A.val b - A.val (h u.val.2))) := by
    unfold z p
    have hsub : On univ (fun x => b x - h u.val.2 x) := hb.sub (ha _)
    have hprod : On univ (fun x => h u.val.1 x * (b x - h u.val.2 x)) := (ha _).mul hsub
    rw [A.mul (on_const _) hprod,A.const,A.mul (ha _) hsub,A.sub hb (ha _)]
  simp_rw [he'] at he
  exact_mod_cast pair_test (K:=K) (fun i => A.val (h i)) (A.val b) hd (fun u => (q u:ℝ)) c he t

end MatrixComplexity.TransformerCacheUpdates
