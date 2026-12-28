import MatrixComplexityLean.SeedRadius
import MatrixComplexityLean.SeedJoin

/-! # Passing from a graph germ to a linked disk -/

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

open Link
namespace Family

variable {M N : A → ℕ} (S : Family A p d q M N)
variable (σ : ℝ →+* K) (o : Alphabet K) (u : XY p d q → K) (μ : ℝ) (y : DiskVars A p d q → K)

local notation "ι" => RingHom.id ℝ

structure Patch (u : XY p d q → ℝ) : Prop where
  valid : ∀ i, (S i).valid ι realOps (graphPoint u)
  accepts : ∀ᶠ x in 𝓝 u, ∀ i, (S i).res ι realOps (graphPoint x) = 0
  isolates : ∀ᶠ e in 𝓝 (0 : Zed p q → ℝ),
    (∀ i, (S i).res ι realOps (translate u e) = 0) → e = 0

variable {S} {u : XY p d q → ℝ}

theorem input_zero (u : XY p d q → ℝ) (i : A) :
    input ι u μ 0 i = graphPoint u := by
  rw [input,point,map_zero,add_zero]
  change translate u 0 = _
  simp [translate,graphPoint]

theorem Patch.link (h : Patch S u) :
    ∃ R : ℝ, 0 < R ∧ Invariant R ∧ Isolated S μ u R := by
  have h1 : ∀ᶠ z in 𝓝 (0 : DiskVars A p d q → ℝ),
      ∀ i, (S i).valid ι realOps (input ι u μ z i) := by
    apply eventually_all.mpr
    intro i
    have ht := (analytic_input μ u 0 i).continuousAt.tendsto
    rw [input_zero] at ht
    exact ht.eventually ((h.valid i).eventually real_smooth)
  have h2 : ∀ᶠ v in 𝓝 (0 : A × XY p d q → ℝ),
      ∀ i, (S i).res ι realOps (input ι u μ (vert (Zed p q) v) i) = 0 := by
    apply eventually_all.mpr
    intro i
    have he : Tendsto (fun v => point ι u μ (vert (Zed p q) v) i) (𝓝 0) (𝓝 u) := by
      have hc : Continuous (fun v => point ι u μ (vert (Zed p q) v) i) := by
        change Continuous (fun v : A × XY p d q → ℝ => fun j => u j + μ * v (i,j))
        fun_prop
      have ht := hc.tendsto 0
      have hz : vert (Zed p q) (0 : A × XY p d q → ℝ) = 0 := by ext j; cases j <;> rfl
      rw [hz,point,map_zero,add_zero] at ht
      exact ht
    filter_upwards [he.eventually h.accepts] with v hv
    rw [input,translate,show Link.left (vert (Zed p q) v) = 0 from rfl,add_zero]
    exact hv i
  obtain ⟨r,hr,hr',he⟩ := small_disk h1
  obtain ⟨s,hs,hs',hf⟩ := small_disk h2
  obtain ⟨t,ht,ht',hg⟩ := small_disk h.isolates
  refine ⟨min r (min s t),lt_min hr (lt_min hs ht),hr'.min (hs'.min ht'),?_,?_,?_⟩
  · exact fun z hz => he z (disk_down (min_le_left _ _) hz)
  · exact fun v hv => hf v (disk_down ((min_le_right _ _).trans (min_le_left _ _)) hv)
  · intro e he' hc
    apply hg _ (disk_down ((min_le_right _ _).trans (min_le_right _ _)) he')
    intro i
    have hz : shift ι μ i (hori (A × XY p d q) e) = 0 := by ext; simp [shift,hori]
    have hh := hc i
    rw [input,point,hz,add_zero] at hh
    exact hh

end Family

end MatrixComplexity.LimitedRandomness
