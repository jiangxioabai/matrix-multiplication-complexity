import MatrixComplexityLean.VerificationTameChoice
import MatrixComplexityLean.VerificationCylindricalStrip
import MatrixComplexityLean.VerificationBorderLimit
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# External real geometry and the first-band argument

The two named external inputs are o-minimality of the real exponential
field (Wilkie, 1996) and cylindrical C² cell decomposition (van den Dries
and Miller, 1996, and van den Dries, 1998). Only the general consequences
about finite cells appear in the interface. Uniformity in the final
variable and stabilization of the signs are derived below.
-/

noncomputable section
namespace MatrixComplexity.MatrixProductVerification

open FirstOrder Set Filter AnalyticRank
open scoped ContDiff Topology

variable {L : Language} [L.Structure ℝ]

/-- One-dimensional definable sets are finite unions of intervals
(including singletons). Real parameters are allowed. -/
def OMinimal (L : Language) [L.Structure ℝ] : Prop :=
  ∀ S : Set ℝ, Definable univ L {q : Unit → ℝ | q () ∈ S} →
    ∃ pieces : Finset (Set ℝ), (∀ P ∈ pieces, OrdConnected P) ∧
      ∀ t, t ∈ S ↔ ∃ P ∈ pieces, t ∈ P

abbrev BlockSpace (I J D : Type) := (I → ℝ) × ((J → ℝ) × (D → ℝ))
abbrev BlockVars (I J D : Type) := (I ⊕ J) ⊕ (D ⊕ Unit)

def pack {I J D : Type} (w : BlockSpace I J D) (t : ℝ) : BlockVars I J D → ℝ :=
  Sum.elim (Sum.elim w.1 w.2.1) (Sum.elim w.2.2 (fun _ => t))

/-- Form of C² cell decomposition on an open base cell. Coordinates
are grouped into three blocks of arbitrary sizes, followed by the
vertical coordinate. A partition compatible with 0 and τ is restricted
to an open base cell meeting the prescribed open set. For a point
in a band, only smoothness with the last coordinate fixed is needed.
The graph case has no smoothness obligation. -/
def CylindricalC2 (L : Language) [L.Structure ℝ] : Prop :=
  ∀ {I J D E : Type} [Fintype I] [Fintype J] [Fintype D] [Fintype E]
    (g : (BlockVars I J D → ℝ) → E → ℝ), DefinableMap L univ g →
    ∀ (U : Set (BlockSpace I J D)), IsOpen U → U.Nonempty →
    ∀ τ : ℝ, 0 < τ →
    ∃ (V : Set (BlockSpace I J D)) (n : ℕ) (cell : Fin n → BlockSpace I J D → Set ℝ),
      IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      (∀ x ∈ V, ∀ t ∈ Ioo 0 τ, ∃ d, t ∈ cell d x) ∧
      ∀ d, (∃ f : BlockSpace I J D → ℝ, ∀ x ∈ V, cell d x = {f x}) ∨
        ∃ lo hi : BlockSpace I J D → ℝ, ContinuousOn hi V ∧
          ((∀ x ∈ V, lo x = 0) ∨ (∀ x ∈ V, 0 < lo x)) ∧
          (∀ x ∈ V, cell d x = Ioo (lo x) (hi x)) ∧
          ∀ x ∈ V, ∀ t ∈ cell d x,
            ContDiffAt ℝ ((1 : ℕ∞ω) + 1) (fun w => g (pack w t)) x

/-- The two classical external theorems, with a common presentation
of the underlying first-order structure. -/
def Wilkie : Prop :=
  ∃ (L : Language.{0,0}) (_ : L.Structure ℝ), ExpField L ∧ OMinimal L

def SmoothCellDecomposition : Prop :=
  ∀ (L : Language.{0,0}) [L.Structure ℝ], ExpField L → OMinimal L → CylindricalC2 L

theorem OMinimal.stabilizes (o : OMinimal L) (S : Set ℝ)
    (hs : Definable univ L {q : Unit → ℝ | q () ∈ S}) :
    (∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ S) ∨ ∀ᶠ t in 𝓝[>] (0:ℝ), t ∉ S := by
  let H (b : Bool) := if b then S else Sᶜ
  have hH (b) : Definable univ L {q : Unit → ℝ | q () ∈ H b} := by
    cases b
    · exact hs.compl
    · exact hs
  choose pieces hp he using fun b => o (H b) (hH b)
  have hc : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ b, t ∈ H b := by
    filter_upwards with t
    by_cases h : t ∈ S
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨b,hb⟩ := exists_eventually_mem_of_finite_interval_cover H pieces hp he hc
  cases b
  · exact Or.inr hb
  · exact Or.inl hb

variable {I J D E : Type} [Fintype I] [Fintype J] [Fintype D] [Fintype E]

theorem CylindricalC2.smooth_strip (cellular : CylindricalC2 L)
    {g : (BlockVars I J D → ℝ) → E → ℝ} (hg : DefinableMap L univ g)
    {U : Set (BlockSpace I J D)} (hu : IsOpen U) (hne : U.Nonempty)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ (X : Set (I → ℝ)) (Y : Set (J → ℝ)) (W : Set (D → ℝ)),
      IsOpen X ∧ IsOpen Y ∧ IsOpen W ∧ (X ×ˢ (Y ×ˢ W)).Nonempty ∧ X ×ˢ (Y ×ˢ W) ⊆ U ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ X, ∀ y ∈ Y, ∀ v ∈ W,
        ContDiffAt ℝ ((1 : ℕ∞ω)+1) (fun w => g (pack w t)) (x,y,v) := by
  obtain ⟨V,n,cell,hV,hne',hsub,hcov,hbands⟩ := cellular g hg U hu hne τ hτ
  have hs : ∀ d, (∃ f : BlockSpace I J D → ℝ, ∀ x ∈ V, cell d x = {f x}) ∨
      ∃ lo hi : BlockSpace I J D → ℝ, ContinuousOn hi V ∧
        ((∀ x ∈ V, lo x = 0) ∨ (∀ x ∈ V, 0 < lo x)) ∧
        (∀ x ∈ V, cell d x = Ioo (lo x) (hi x)) := by
    intro d
    rcases hbands d with h | ⟨l,u,a,b,c,_⟩
    · exact Or.inl h
    · exact Or.inr ⟨l,u,a,b,c⟩
  obtain ⟨d,B,δ,hB,⟨⟨x,y,v⟩,hx⟩,hb,hδ,_,hin⟩ := exists_open_uniform_firstBand
    hV hne' hτ cell hcov hs
  rcases hbands d with ⟨f,hf⟩ | ⟨_,_,_,_,_,hsm⟩
  · have h := hin _ hx
    rw [hf _ (hb hx)] at h
    have h₁ := mem_singleton_iff.mp (h (show δ/2 ∈ Ioo 0 δ from ⟨by linarith,by linarith⟩))
    have h₂ := mem_singleton_iff.mp (h (show δ/3 ∈ Ioo 0 δ from ⟨by linarith,by linarith⟩))
    linarith
  · obtain ⟨X,R,hX,hx',hR,hyv,hXR⟩ := mem_nhds_prod_iff'.mp (hB.mem_nhds hx)
    obtain ⟨Y,W,hY,hy,hW,hv,hYW⟩ := mem_nhds_prod_iff'.mp (hR.mem_nhds hyv)
    have hbox : X ×ˢ (Y ×ˢ W) ⊆ B := fun _ h => hXR ⟨h.1,hYW h.2⟩
    refine ⟨X,Y,W,hX,hY,hW,⟨(x,y,v),hx',hy,hv⟩,hbox.trans (hb.trans hsub),?_⟩
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    intro a ha b hc c hd
    have hmem := hbox (show (a,b,c) ∈ X ×ˢ (Y ×ˢ W) from ⟨ha,hc,hd⟩)
    exact hsm _ (hb hmem) t (hin _ hmem ht)

end MatrixComplexity.MatrixProductVerification
