import MatrixComplexityLean.TrafficTangents

/-! # A replay with a single derivative lane and a bounded live set -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {Q : Task Y Z} {ρ : Data Y → Data X} {A : Finset (Scalar X)}
  {f g : Scalar X} {a b : Scalar X → Scalar Y} {U : Set (Data X)}
  {D : Scalar X → Scalar X → Scalar Y} {B : Set (Scalar X)}

def seeded (ρ : Data Y → Data X) (A : Set (Scalar X)) :=
  insert (0 : Scalar Y) (insert 1 (baseVal ρ '' A))

theorem buffer_size (ρ : Data Y → Data X) {A : Set (Scalar X)} (h : Small A M) :
    Small (seeded ρ A) (M+2) := ((h.image _).insert _).insert _

theorem stock_size (ρ : Data Y → Data X) (D : Scalar X → Scalar X → Scalar Y)
    (i : Scalar X) (h : Small B M) : Small (stock ρ B D i) (M+M) :=
  (h.image _).union (h.image _)

theorem seeded_ready {S : State Y Z} (h : Ready S (baseVal ρ '' B)) : Ready S (seeded ρ B) := by
  rintro f (rfl|rfl|hf)
  · exact Or.inr ⟨_,rfl⟩
  · exact Or.inr ⟨_,rfl⟩
  exact h _ hf

theorem Replay.tangent (hρ : MapsTo ρ Q.domain U)
    (h : Replay U (↑A) M B) :
    ∃ D, (∀ f ∈ B, Tangent Q ρ A f (D f)) ∧
      ∀ i, Keep Q (seeded ρ A) (M+M+5) (stock ρ B D i) := by
  induction h with
  | base h =>
    let D : Scalar X → Scalar X → Scalar Y := fun f i _ => if i=f then 1 else 0
    refine ⟨D,?_,fun i => .known ?_⟩
    · intro f hf z hz p hp w hw
      simpa [D,ite_mul,show f ∈ A from hf] using hw f hf
    · rintro f (hf|⟨g,_,rfl⟩)
      · exact Or.inr (Or.inr hf)
      by_cases h : i = g
      · exact Or.inr (Or.inl (by simp [D,h];rfl))
      · exact Or.inl (by simp [D,h];rfl)
  | thin _ he ih =>
    obtain ⟨D,hD,hh⟩ := ih
    exact ⟨_,fun f hf => hD _ (he hf),fun i => (hh i).thin
      (union_subset_union (image_mono he) (image_mono he))⟩
  | @step B C f h g e hc ih =>
    obtain ⟨D,hD,hh⟩ := ih
    obtain ⟨a,ha,he⟩ := g.tangent hρ hD
    let D' := Function.update D f a
    refine ⟨D',?_,?_⟩
    · intro u hu
      by_cases hv : u=f
      · subst u;simpa [D'] using ha
      · rw [show D' u = D u from Function.update_of_ne hv _ _]
        exact hD u ((e hu).resolve_left hv)
    · intro i
      have hb := stock_size ρ D i h.size
      have h1 := (hh i).step hb (by omega : M+M+4 ≤ M+M+5) (he i).1
      have h2 := h1.step (hb.insert _) (by omega : M+M+1+4 ≤ M+M+5)
        ((he i).2.pre (subset_insert _ _))
      apply h2.thin
      rintro u (⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)
      · rcases e hv with rfl|hu
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨v,hu,rfl⟩))
      · by_cases hx : v=f
        · subst v;exact Or.inl (by simp [D'])
        · exact Or.inr (Or.inr (Or.inr ⟨v,(e hv).resolve_left hx,by simp [D',hx]⟩))

end MatrixComplexity.Communication
