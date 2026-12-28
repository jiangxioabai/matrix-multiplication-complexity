import MatrixComplexityLean.HigherProjection

/-! # Sparse tests for rational independence on every nonempty open set -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


theorem independent_on [Fintype X] [Fintype I] [DecidableEq I]
    {U : Set (Data X)} {x₀ : Data X} (ho : IsOpen U) (hx : x₀ ∈ U)
    (f : I → Scalar X) (z : I → Data X)
    (ha : ∀ i, On univ (f i)) (hz : ∀ i, f i 0 = 0)
    (hp : ∀ i j, f j (z i) = if j = i then 1 else 0) :
    LinearIndependent ℚ (fun i => shift U x₀ (f i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let g : Scalar X := fun x => ∑ j, (c j:ℝ) * f j x
  have hg : On univ g := fun x h =>
    Finset.analyticAt_fun_sum Finset.univ fun j _ => analyticAt_const.fun_mul (ha j x h)
  have he : g =ᶠ[𝓝 x₀] fun _ => g x₀ := by
    filter_upwards [ho.mem_nhds hx] with x h
    have hh := congrFun hc x
    simp only [Finset.sum_apply,Pi.smul_apply,Rat.smul_def,shift_apply h,Pi.zero_apply,
      mul_sub,Finset.sum_sub_distrib] at hh
    exact sub_eq_zero.mp hh
  have hr (x) : g x = g x₀ := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hg
    (on_const _) isPreconnected_univ (mem_univ _) he (mem_univ x)
  have h := (hr (z i)).trans (hr 0).symm
  simp [g,hp,hz] at h
  exact h

theorem dual_test {V : Type} [AddCommGroup V] [Module ℚ V] {v : I → V}
    (hv : LinearIndependent ℚ v) [DecidableEq I] (i : I) :
    ∃ θ : V →ₗ[ℚ] ℝ, ∀ j, θ (v j) = if j = i then 1 else 0 := by
  let f := (Algebra.linearMap ℚ ℝ).comp ((Finsupp.lapply i).comp hv.repr)
  obtain ⟨θ,hθ⟩ := f.exists_extend
  refine ⟨θ,fun j => ?_⟩
  have hu := DFunLike.congr_fun hθ ⟨v j,Submodule.subset_span (mem_range_self j)⟩
  change θ (v j) = _ at hu
  rw [hu]
  simp only [f,LinearMap.comp_apply]
  rw [hv.repr_eq_single j _ rfl]
  simp [Finsupp.single_apply,apply_ite]

def pulse (d : ℕ) [NeZero d] (i : Fin n) : Mat n d :=
  Matrix.of fun j u => if u = 0 then (if j = i then 1 else 0) else 0

abbrev Off (n : ℕ) [NeZero n] := {p : Pair n // p ≠ (0,0)}
abbrev TensorIndices (n : ℕ) [NeZero n] := Fin n × Off n

def delta [NeZero n] (mode : Kind) (i : Fin n) (p : Pair n) : Scalar (Input n d) :=
  fun x => scoreAt mode i p x - scoreAt mode i (0,0) x

def tensorGen [NeZero n] (t : TensorIndices n) : Scalar (Input n d) :=
  delta .tensor t.1 t.2.val

def tensorPoint [NeZero n] [NeZero d] (t : TensorIndices n) : Data (Input n d) :=
  assign (pulse d t.1) (pulse d t.2.val.1) (pulse d t.2.val.2) 0 0

theorem pulse_value [NeZero d] (i j k i' j' k' : Fin n) :
    tensorScore (pulse d i) (pulse d j) (pulse d k) i' j' k' =
      if i' = i ∧ j' = j ∧ k' = k then 1 else 0 := by
  rw [tensorScore,Finset.sum_eq_single (0 : Fin d)]
  · simp [pulse,ite_and]; split_ifs <;> rfl
  · intro u _ hu; simp [pulse,hu]
  · simp

theorem tensor_test [NeZero n] [NeZero d] (i j : TensorIndices n) :
    tensorGen j (tensorPoint (d:=d) i) = if j = i then 1 else 0 := by
  let a := pulse d i.1
  let b := pulse d i.2.val.1
  let c := pulse d i.2.val.2
  change tensorScore a b c j.1 j.2.val.1 j.2.val.2 - tensorScore a b c j.1 0 0 = _
  have h : ¬(j.1 = i.1 ∧ 0 = i.2.val.1 ∧ 0 = i.2.val.2) :=
    fun x => i.2.prop (Prod.ext x.2.1.symm x.2.2.symm)
  simp only [a,b,c,pulse_value,if_neg h,sub_zero,Prod.ext_iff,Subtype.ext_iff]

theorem tensor_independent [NeZero n] [NeZero d]
    {U : Set (Data (Input n d))} {x₀ : Data (Input n d)} (ho : IsOpen U) (hx : x₀ ∈ U) :
    LinearIndependent ℚ (fun i : TensorIndices n => shift U x₀ (tensorGen i)) := by
  apply independent_on ho hx tensorGen tensorPoint _ _ tensor_test
  · intro i; exact (score_on _ _ _).sub (score_on _ _ _)
  · intro i; simp [tensorGen,delta,scoreAt,scores,tensorScore,Q,K₁,K₂]

theorem tensor_card (n : ℕ) [NeZero n] : Fintype.card (TensorIndices n) = n^3-n := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_subtype_compl (p:=fun x : Pair n => x = (0,0))]
  simp [Pair,Row,Nat.mul_sub]
  ring_nf

end MatrixComplexity.TensorAttention
