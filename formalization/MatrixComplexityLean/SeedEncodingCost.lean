import MatrixComplexityLean.SeedBlockIdentity

/-! # Addition-only preparation of a compressed instance -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Construction
variable [RCLike F] {R : Rules F} {P Q B C : Bank F I} {f g : Signal F I}
  {out : (I → F) → Bill} {u₁ u₂ v₁ v₂ : ℕ}


variable (L : Split p a r) (M : Split q b s)

theorem access (f : J → I) (i : Option J) : (fun x => readAt x f i) ∈ start F I := by
  cases i with
  | none => exact Or.inr ⟨0,rfl⟩
  | some j => exact Or.inl ⟨_,rfl⟩

theorem access2 (f : J → X → I) (i : Option J) (j : Option X) :
    (fun x => readTwo x f i j) ∈ start F I := by
  cases i <;> cases j <;> first | exact Or.inr ⟨0,rfl⟩ | exact Or.inl ⟨_,rfl⟩

abbrev LineBank (x : (I → F) → J → F) : Bank F I := range (fun j z => x z j)

variable {h : Fin a → ℕ} {g : Fin b → ℕ}
def encWork (p d q l : ℕ) := Deck.entries p d q*(4*l+1)

theorem encode_cost (d : ℕ) (hh : ∀ i, h i < 2^l) (hg : ∀ j, g j < 2^l) :
    Can R (start F (XYZ p d q)) 0 (encWork (a*r) d (b*s) l)
      (LineBank (fun x => encode L M x h g)) := by
  let xL (z : Fin r × Fin d) (x : XYZ p d q → F) := encL L x h z.1 z.2
  let xR (z : Fin d × Fin s) (x : XYZ p d q → F) := encR M x g z.1 z.2
  let xC (z : Fin r × Fin s) (x : XYZ p d q → F) := encC L M x h g z.1 z.2
  have hl := Can.array (R:=R) xL (fun z =>
    Can.weights Can.initial (fun u x => blockL L x z.1 z.2 u)
      (fun i => access _ _) _ hh)
  have hr := Can.array (R:=R) xR (fun z =>
    Can.weights Can.initial (fun v x => blockR M x z.1 z.2 v)
      (fun j => access _ _) _ hg)
  have hv (z : Fin a × Fin b) : h z.1 * g z.2 < 2^(l+l) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (hh _) (hg _)

  have hc := Can.array (R:=R) (m:=0) (n:=size (Fin a × Fin b)*(2*(l+l)+1)) xC (fun z => by
    simpa only [xC,encC,Nat.cast_mul] using
      Can.weights (R:=R) (F:=F) (I:=XYZ p d q) Can.initial
        (fun u x => blockC L M x z.1 z.2 u) (fun i => access2 _ _ _)
        (fun z => h z.1*g z.2) hv)
  apply (((hl.pair hr).pair hc).budget _ _).select
  · rintro _ ⟨(⟨i,k⟩|⟨k,j⟩)|⟨i,j⟩,rfl⟩
    · exact Or.inl (Or.inl ⟨(i,k),rfl⟩)
    · exact Or.inl (Or.inr ⟨(k,j),rfl⟩)
    exact Or.inr ⟨(i,j),rfl⟩
  · simp
  simp only [size,Fintype.card_prod,Fintype.card_fin,encWork,Deck.entries]
  have he : 2*l+1 ≤ 4*l+1 := by omega
  calc
    _ ≤ r*d*(a*(4*l+1))+d*s*(b*(4*l+1))+r*s*(a*b*(2*(l+l)+1)) := by gcongr
    _ = _ := by ring

end Construction

end Machines

end MatrixComplexity.LimitedRandomness
