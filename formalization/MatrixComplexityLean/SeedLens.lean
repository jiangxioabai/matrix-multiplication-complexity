import MatrixComplexityLean.SeedRecovery

/-! # Finite observations of one-variable germs -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

/-- A field with representatives on a punctured interval. Each finite
collection of field calculations is valid at all sufficiently small
positive parameters. The last law is the one-variable limit dichotomy. -/
structure Lens (F K : Type) [RCLike F] [Field K] where
  lift : F →+* K
  read : ℝ → K → F
  const : ∀ a, ∀ᶠ t in 𝓝[>] (0:ℝ), read t (lift a) = a
  add : ∀ x y, ∀ᶠ t in 𝓝[>] (0:ℝ), read t (x+y) = read t x + read t y
  mul : ∀ x y, ∀ᶠ t in 𝓝[>] (0:ℝ), read t (x*y) = read t x * read t y
  inv : ∀ x, ∀ᶠ t in 𝓝[>] (0:ℝ), read t x⁻¹ = (read t x)⁻¹
  faithful : ∀ x, (∀ᶠ t in 𝓝[>] (0:ℝ), read t x = 0) → x = 0
  limit : ∀ x, (∃ a, Tendsto (fun t => read t x) (𝓝[>] 0) (𝓝 a)) ∨
    Tendsto (fun t => read t x⁻¹) (𝓝[>] 0) (𝓝 0)

namespace Lens

variable {K : Type} [RCLike F] [Field K] {L : Lens F K}
variable {x y : K} {a b : F}


def Near (L : Lens F K) (x : K) (a : F) := Tendsto (fun t => L.read t x) (𝓝[>] 0) (𝓝 a)
abbrev Small (L : Lens F K) (x : K) := L.Near x 0
def Limited (L : Lens F K) (x : K) := ∃ a, L.Near x a

theorem zero (L : Lens F K) : ∀ᶠ t in 𝓝[>] (0:ℝ), L.read t 0 = 0 := by
  simpa only [map_zero] using L.const 0

theorem neg (L : Lens F K) (x : K) : ∀ᶠ t in 𝓝[>] (0:ℝ), L.read t (-x) = - L.read t x := by
  filter_upwards [L.zero,L.add x (-x)] with t ht he
  rw [add_neg_cancel,ht] at he
  exact eq_neg_of_add_eq_zero_right he.symm

theorem sub (L : Lens F K) (x y : K) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), L.read t (x-y) = L.read t x - L.read t y := by
  filter_upwards [L.neg y,L.add x (-y)] with t ht he
  rw [sub_eq_add_neg,he,ht,sub_eq_add_neg]

theorem sum (L : Lens F K) (s : Finset I) (f : I → K) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), L.read t (∑ i ∈ s, f i) = ∑ i ∈ s, L.read t (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using L.zero
  | @insert i s hi ih =>
    filter_upwards [ih,L.add (f i) (∑ x ∈ s, f x)] with t h h'
    simp only [Finset.sum_insert hi,h,h']

theorem near_lift (L : Lens F K) (a : F) : L.Near (L.lift a) a :=
  tendsto_const_nhds.congr' ((L.const a).mono (fun _ e => e.symm))

theorem small_zero (L : Lens F K) : L.Small 0 := by simpa using L.near_lift 0
theorem near_one (L : Lens F K) : L.Near 1 1 := by simpa using L.near_lift 1

theorem Near.unique (h : L.Near x a) (g : L.Near x b) : a = b := tendsto_nhds_unique h g

theorem Near.limited (h : L.Near x a) : L.Limited x := ⟨a,h⟩

theorem Near.add (h : L.Near x a) (g : L.Near y b) : L.Near (x+y) (a+b) :=
  (Tendsto.add h g).congr' ((L.add x y).mono fun _ e => e.symm)

theorem Near.mul (h : L.Near x a) (g : L.Near y b) : L.Near (x*y) (a*b) :=
  (Tendsto.mul h g).congr' ((L.mul x y).mono fun _ e => e.symm)

theorem Near.neg (h : L.Near x a) : L.Near (-x) (-a) :=
  (Tendsto.neg h).congr' ((L.neg x).mono fun _ e => e.symm)

theorem Near.sub (h : L.Near x a) (g : L.Near y b) : L.Near (x-y) (a-b) :=
  (Tendsto.sub h g).congr' ((L.sub x y).mono fun _ e => e.symm)

theorem Near.inv (h : L.Near x a) (ha : a ≠ 0) : L.Near x⁻¹ a⁻¹ :=
  (Tendsto.inv₀ h ha).congr' ((L.inv x).mono fun _ e => e.symm)

theorem near_sum {f : I → K} {g : I → F} (s : Finset I) (h : ∀ i ∈ s, L.Near (f i) (g i)) :
    L.Near (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  (tendsto_finsetSum _ h).congr' ((L.sum s f).mono fun _ e => e.symm)

theorem Near.times (h : L.Small x) (g : L.Limited y) : L.Small (x*y) := by
  obtain ⟨_,e⟩ := g
  simpa using h.mul e

theorem Near.left (h : L.Small x) (g : L.Limited y) : L.Small (y*x) :=
  mul_comm x y ▸ h.times g

theorem Limited.add (h : L.Limited x) (g : L.Limited y) : L.Limited (x+y) :=
  let ⟨_,u⟩ := h; let ⟨_,v⟩ := g; (u.add v).limited

theorem Limited.mul (h : L.Limited x) (g : L.Limited y) : L.Limited (x*y) :=
  let ⟨_,u⟩ := h; let ⟨_,v⟩ := g; (u.mul v).limited

theorem Limited.neg (h : L.Limited x) : L.Limited (-x) :=
  let ⟨_,u⟩ := h; u.neg.limited

theorem limited_sum {f : I → K} (s : Finset I) (h : ∀ i, L.Limited (f i)) :
    L.Limited (∑ i ∈ s, f i) := by
  choose g hg using h
  exact (near_sum s (fun i _ => hg i)).limited

theorem small_sum {f : I → K} (s : Finset I) (h : ∀ i, L.Small (f i)) :
    L.Small (∑ i ∈ s, f i) := by simpa using near_sum s (g:=fun _ => 0) (fun i _ => h i)

end Lens

end MatrixComplexity.LimitedRandomness
