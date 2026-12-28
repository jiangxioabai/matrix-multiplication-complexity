import MatrixComplexityLean.HigherOptimized
import MatrixComplexityLean.HigherGrouping

/-! # Baseline and uniform tensor attention bounds -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open DeltaRule AsymptoticCosts

variable {α κ : ℝ}

theorem baseline_rate (ha : 0 ≤ α) :
    NatUpper (fun n => size .tensor n (side α n)) (gamma α) := by
  obtain ⟨_,h₂,h₃⟩ := omega_pairs zero_le_one ha (show (0:ℝ) ≤ 2 by norm_num)
  have hw : NatUpper (fun n => rectWork n (side α n) (n*n)) (gamma α) := by
    have h := weighted_work_upper zero_le_one ha (show (0:ℝ) ≤ 2 by norm_num)
    rwa [show weightedWork 1 α 2 = fun n => (rectWork n (side α n) (n*n):ℝ) by
      funext n; simp [weightedWork,side_two]] at h
  have hd : NatUpper (side α) α := (side_growth ha).upper
  have h₂' := (hd.mul (n_upper.mul n_upper)).weaken (show _ ≤ gamma α by unfold gamma; linarith)
  have h₃' := (n_upper.mul (n_upper.mul n_upper)).weaken (show _ ≤ gamma α by unfold gamma;linarith)
  apply (((h₂'.add hw).add (h₃'.scale 6)).add (n_upper.weaken
    (show 1 ≤ gamma α by unfold gamma;linarith))).reduce
  filter_upwards [eventually_gt_atTop 0] with n hn
  haveI : NeZero n := ⟨hn.ne'⟩
  apply (size_le (tensor_circuit (baseline n (side α n))).eac).trans
  unfold baselineWork
  exact le_of_eq (by ring)

def widen (e : Fin d ↪ Fin m) (x : Data (Input n d)) : Data (Input n m) :=
  assign (Matrix.of fun i => relabel e (fun t => .inl (.inl (i,t))) x)
    (Matrix.of fun i => relabel e (fun t => .inl (.inr (.inl (i,t)))) x)
    (Matrix.of fun i => relabel e (fun t => .inl (.inr (.inr (i,t)))) x)
    (values x) (weights x)

theorem widen_free (e : Fin d ↪ Fin m) : DF (widen (n:=n) e) 0 := by
  apply alias_work
  rintro ((⟨i,u⟩|⟨i,u⟩|⟨i,u⟩)|v)
  · exact relabel_alias e (fun t => (.inl (.inl (i,t)) : Input n d)) u
  · exact relabel_alias e (fun t => (.inl (.inr (.inl (i,t))) : Input n d)) u
  · exact relabel_alias e (fun t => (.inl (.inr (.inr (i,t))) : Input n d)) u
  · cases v <;> exact Or.inr ⟨_,fun _ => rfl⟩

theorem widen_eq (e : Fin d ↪ Fin m) (x : Data (Input n d)) :
    attention .tensor (widen e x) = attention .tensor x := by
  have h : scores .tensor x = scores .tensor (widen e x) := by
    funext i j k
    simp only [scores,tensorScore,Q,K₁,K₂,Matrix.of_apply,widen,assign,Sum.elim_inl,Sum.elim_inr]
    apply Fintype.sum_of_injective e e.injective
    · intro t ht
      rw [relabel_miss e _ _ _ ht,zero_mul,zero_mul]
    · intro t
      simp only [relabel_at]
  rw [attention,attention,h]
  rfl

theorem tensor_mono [NeZero n] (hd : d ≤ m) : size .tensor n d ≤ size .tensor n m := by
  let e : Fin d ↪ Fin m := ⟨Fin.castLE hd,Fin.castLE_injective hd⟩
  have h := ((widen_free (n:=n) e).asEAC univ).thenDo (attained .tensor n m)
  rw [zero_add] at h
  exact size_le (h.congr fun x i => congrFun (widen_eq e x) i)

theorem tensor_uniform (modes : GradedModes) (hr : PartitionLaw κ)
    (H : Hypothesis21) (w : ℕ → ℕ) (hw : ∀ᶠ n in atTop, 1 ≤ w n ∧ w n ≤ side ac n) :
    PowerGrowth (fun n => (size .tensor n (w n):ℝ)) 3 := by
  have hu := tensor_cubic modes hr H (show 0 < ac by linarith [cubic_enclosure.1]) le_rfl
  refine ⟨hu.upper.reduce ?_, lowerBound_of_scaled_bound (show (0:ℝ) < 2 by norm_num) ?_⟩
  · filter_upwards [hw,eventually_gt_atTop 0] with n h hn
    haveI : NeZero n := ⟨hn.ne'⟩
    exact_mod_cast tensor_mono (n:=n) h.2
  · filter_upwards [hw,eventually_ge_atTop 2] with n h hn
    haveI : NeZero n := ⟨by omega⟩
    haveI : NeZero (w n) := ⟨by omega⟩
    have hh := (cubic n (w n)).1
    have hm : 2*n ≤ n^3 := by nlinarith [Nat.mul_le_mul_right n (show 2 ≤ n^2 by nlinarith)]
    rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact_mod_cast (show n^3 ≤ 2 * size .tensor n (w n) by omega)

end MatrixComplexity.TensorAttention
