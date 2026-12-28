import MatrixComplexityLean.SeedThinNormCost
import MatrixComplexityLean.SeedThinPair

/-! # Applying an integer compression to arbitrary registers at no nonlinear cost -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Thin
open Construction
variable {ρ : Rules ℝ} {P Q : Bank ℝ I} (hc : Can.Constants P)
  (Z : (I → ℝ) → Triple p d) (hz : LineBank Z ⊆ P)

theorem Short.times {x y : ℝ} (hx : Short l x) (hy : Short n y) : Short (l+n) (x*y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a*b,by rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt ha hb,by simp⟩

include hc in
theorem linear [Fintype J] (f : J → ℝ) (hf : ∀ j, Short l (f j)) (g : J → Signal ℝ I)
    (hg : ∀ j, g j ∈ P) : Can ρ P 0 (size J*(2*l+1)) {fun x => ∑ j, f j*g j x} := by
  choose a ha he using hf
  simp_rw [he]
  exact Can.weights hc g hg _ ha

include hc hz
theorem outer_cost (L : Layout p a r) {f g : Fin a → ℝ}
    (hf : ∀ j, Short l (f j)) (hg : ∀ j, Short l (g j)) :
    Can ρ P 0 (encWork (a*r) d (a*r) l) (LineBank fun x => outer L (Z x) f g) := by
  let X (i : Fin r × Fin d) (x) := ∑ j, f j * lhs (Z x) (L (j,i.1)) i.2
  let Y (i : Fin d × Fin r) (x) := ∑ j, g j * rhs (Z x) i.1 (L (j,i.2))
  let C (i : Zed r r) (x) := mix L (claim (Z x)) f g i
  have hX := Can.array (R:=ρ) X (fun i => linear hc f hf
    (fun j x => lhs (Z x) (L (j,i.1)) i.2) (fun j => hz ⟨.inl (.inl _),rfl⟩))
  have hY := Can.array (R:=ρ) Y (fun i => linear hc g hg
    (fun j x => rhs (Z x) i.1 (L (j,i.2))) (fun j => hz ⟨.inl (.inr _),rfl⟩))
  have hC := Can.array (R:=ρ) (m:=0) (n:=size (Zed a a)*(2*(l+l)+1)) C (fun i => by
    have hh := linear (ρ:=ρ) hc (fun j : Zed a a => f j.1*g j.2)
      (fun j => (hf j.1).times (hg j.2))
      (fun j x => claim (Z x) (L (j.1,i.1),L (j.2,i.2))) (fun j => hz ⟨.inr _,rfl⟩)
    simpa only [Zed,Fintype.sum_prod_type] using! hh)
  apply (((hX.pair hY).pair hC).budget _ _).select
  · rintro _ ⟨(⟨i,k⟩|⟨k,j⟩)|⟨i,j⟩,rfl⟩
    · exact Or.inl (Or.inl ⟨(i,k),rfl⟩)
    · exact Or.inl (Or.inr ⟨(k,j),rfl⟩)
    exact Or.inr ⟨(i,j),rfl⟩
  · simp
  simp only [size,Zed,Fintype.card_prod,Fintype.card_fin,encWork,Deck.entries]
  have he : 2*l+1 ≤ 4*l+1 := by omega
  calc
    _ ≤ r*d*(a*(4*l+1))+d*r*(a*(4*l+1))+r*r*(a*a*(2*(l+l)+1)) := by gcongr
    _ = _ := by ring

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
