import MatrixComplexityLean.SeedHolomorphic

/-! # Reducing the analytic system one equation at a time -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

namespace Holomorphic

theorem map_analytic (A : MapV ℂ I J) (x : I → ℂ) : AnalyticAt ℂ A x :=
  (LinearMap.toContinuousLinearMap A).analyticAt _

def stackRows (P : MapV ℂ A (Fin m)) (c : A → ℂ) : MapV ℂ A (Fin (m+1)) :=
  LinearMap.pi (Fin.cons (α:=fun _ : Fin (m+1) => (A → ℂ) →ₗ[ℂ] ℂ) (dotDual c) fun j => (LinearMap.proj j).comp P)

theorem stackRows_zero {P : MapV ℂ A (Fin m)} {c x : A → ℂ} (h : stackRows P c x = 0) :
    dp c x = 0 ∧ P x = 0 := by
  constructor
  · have e := congrFun h 0
    change (Fin.cons (α:=fun _ : Fin (m+1) => (A → ℂ) →ₗ[ℂ] ℂ) (dotDual c) (fun j => (LinearMap.proj j).comp P) 0) x = 0 at e
    rw [Fin.cons_zero] at e
    exact e
  · funext i
    have e := congrFun h i.succ
    change (Fin.cons (α:=fun _ : Fin (m+1) => (A → ℂ) →ₗ[ℂ] ℂ) (dotDual c) (fun j => (LinearMap.proj j).comp P) i.succ) x = 0 at e
    rw [Fin.cons_succ] at e
    exact e

theorem cut_rows (cut : Hyperplane) {f : (I → ℂ) → A → ℂ} (hf : AnalyticAt ℂ f 0)
    (h0 : f 0 = 0) (m : ℕ) {J : Type} [Fintype J] (g : (I → ℂ) → J → ℂ)
    (hg : AnalyticAt ℂ g 0) (h₀ : g 0 = 0)
    (hi : ∀ᶠ x in 𝓝 0, g x = 0 → f x = 0 → x = 0) (hd : dim g ≤ m) :
    ∃ P : MapV ℂ A (Fin m), ∀ᶠ x in 𝓝 0, g x = 0 → P (f x) = 0 → x = 0 := by
  induction m generalizing J with
  | zero =>
    exact ⟨0,((single_iff _).mpr (Nat.eq_zero_of_le_zero hd)).mono fun _ h a _ => h a⟩
  | succ m ih =>
    by_cases he : dim g = 0
    · exact ⟨0,((single_iff _).mpr he).mono fun _ h a _ => h a⟩
    obtain ⟨c,hc⟩ := cut g f hg hf h₀ h0 hi (Nat.pos_of_ne_zero he)
    let G := fun x => Sum.elim (g x) (fun _ : Unit => dp c (f x))
    have hG : AnalyticAt ℂ G 0 := by
      apply analyticAt_pi_iff.mpr
      rintro (j|j)
      · exact (analytic_proj j (g 0)).fun_comp hg
      · exact ((LinearMap.toContinuousLinearMap (dotDual c)).analyticAt (f 0)).fun_comp hf
    have hz : G 0 = 0 := by funext j; cases j <;> simp [G,h₀,h0]
    have hs : ∀ᶠ x in 𝓝 0, G x = 0 → f x = 0 → x = 0 := by
      filter_upwards [hi] with x hx he'
      exact hx (funext fun j => congrFun he' (.inl j))
    obtain ⟨P,hP⟩ := ih G hG hz hs (Nat.le_of_lt_succ (hc.trans_le hd))
    refine ⟨stackRows P c,?_⟩
    filter_upwards [hP] with x hx hu hv
    obtain ⟨h1,h2⟩ := stackRows_zero hv
    apply hx _ h2
    funext j; cases j <;> simp [G,hu,h1]

theorem square (cut : Hyperplane) {f : (Fin n → ℂ) → A → ℂ}
    (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (hi : single f) :
    ∃ P : MapV ℂ A (Fin n), single (P ∘ f) := by
  let g := fun _ : Fin n → ℂ => (0 : Unit → ℂ)
  obtain ⟨P,hP⟩ := cut_rows cut hf h0 n g analyticAt_const rfl
    (hi.mono fun _ e _ => e) (by simpa [size] using dim_le g)
  exact ⟨P,hP.mono fun _ h => h rfl⟩

end Holomorphic

end MatrixComplexity.LimitedRandomness
