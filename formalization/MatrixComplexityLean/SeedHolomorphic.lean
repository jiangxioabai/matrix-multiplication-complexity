import MatrixComplexityLean.SeedSliceBorder

/-! # Local analytic dimension as the least number of linear cuts -/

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

def thin (f : (I → ℂ) → J → ℂ) (m : ℕ) :=
  ∃ B : MapV ℂ I (Fin m), ∀ᶠ x in 𝓝 (0 : I → ℂ), f x = 0 → B x = 0 → x = 0

def single (f : (I → ℂ) → J → ℂ) :=
  ∀ᶠ x in 𝓝 (0 : I → ℂ), f x = 0 → x = 0

theorem thin_max (f : (I → ℂ) → J → ℂ) : thin f (size I) := by
  let e := LinearEquiv.ofFinrankEq (R:=ℂ) (I → ℂ) (Fin (size I) → ℂ) (by simp [size])
  exact ⟨e.toLinearMap,Eventually.of_forall fun x _ he => e.injective (he.trans (map_zero e).symm)⟩

def dim (f : (I → ℂ) → J → ℂ) := Nat.find (show ∃ m, thin f m from ⟨_,thin_max f⟩)
def codim (f : (I → ℂ) → J → ℂ) := size I - dim f

theorem dim_le (f : (I → ℂ) → J → ℂ) : dim f ≤ size I := Nat.find_le (thin_max f)
theorem cut_dim (f : (I → ℂ) → J → ℂ) : thin f (dim f) := Nat.find_spec _

theorem single_iff (f : (I → ℂ) → J → ℂ) : single f ↔ dim f = 0 := by
  constructor
  · intro hf
    have he : thin f 0 := ⟨0,hf.mono fun _ h h0 _ => h h0⟩
    exact Nat.eq_zero_of_le_zero (Nat.find_le he)
  · intro h
    obtain ⟨B,hB⟩ := (show thin f 0 by rw [← h]; exact cut_dim _)
    exact hB.mono fun _ e h0 => e h0 (funext fun i => Fin.elim0 i)

def plane (f : (I → ℂ) → J → ℂ) (n : ℕ) :=
  ∃ A : MapV ℂ (Fin n) I, single (fun v => f (A v))

theorem cut_plane (f : (I → ℂ) → J → ℂ) :
    ∃ n, codim f ≤ n ∧ plane f n := by
  obtain ⟨B,hB⟩ := cut_dim f
  let U := LinearMap.ker B
  let n := Module.finrank ℂ U
  have hr := B.finrank_range_add_finrank_ker
  have he := (LinearMap.range B).finrank_le
  rw [Module.finrank_pi] at hr he
  rw [Fintype.card_fin] at he
  have hn : codim f ≤ n := by unfold codim size n U; omega
  let e := LinearEquiv.ofFinrankEq (R:=ℂ) (Fin n → ℂ) U (by simp [n])
  let A := U.subtype.comp e.toLinearMap
  have ht : Tendsto A (𝓝 0) (𝓝 0) := by simpa using A.continuous_of_finiteDimensional.tendsto 0
  refine ⟨n,hn,A,?_⟩
  filter_upwards [ht.eventually hB] with v hv h
  have h₀ : A v = 0 := hv h (e v).property
  exact e.injective ((show e v = 0 from Subtype.ext h₀).trans (map_zero e).symm)

/-- Finite intersection inequality for analytic germs, with local
codimension measured by complementary linear sections. -/
def Intersection : Prop :=
  ∀ {I A : Type} [Fintype I] [Fintype A] {J : A → Type} [∀ i, Fintype (J i)]
    (f : (i : A) → (I → ℂ) → J i → ℂ),
    (∀ i, AnalyticAt ℂ (f i) 0) → (∀ i, f i 0 = 0) →
    codim (fun x (p : Σ i, J i) => f p.1 x p.2) ≤ ∑ i, codim (f i)

/-- A generic hyperplane from a linear system cuts the positive
dimensional components when its base locus is isolated. -/
def Hyperplane : Prop :=
  ∀ {I J A : Type} [Fintype I] [Fintype J] [Fintype A] (f : (I → ℂ) → J → ℂ)
    (g : (I → ℂ) → A → ℂ),
    AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 → f 0 = 0 → g 0 = 0 →
    (∀ᶠ x in 𝓝 0, f x = 0 → g x = 0 → x = 0) → 0 < dim f →
    ∃ c : A → ℂ, dim (fun x => Sum.elim (f x) (fun _ : Unit => dp c (g x))) < dim f

/-- A holomorphic endomorphism near an isolated fibre is locally open,
also at all sufficiently nearby points. -/
def LocalOpen : Prop :=
  ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
    {f : Y → Y} {x : Y}, AnalyticAt ℂ f x →
    (∀ᶠ z in 𝓝 x, f z = f x → z = x) →
    ∀ᶠ y in 𝓝 x, ∀ s ∈ 𝓝 y, f '' s ∈ 𝓝 (f y)

end Holomorphic

end MatrixComplexity.LimitedRandomness
