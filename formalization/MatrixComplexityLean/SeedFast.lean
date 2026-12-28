import MatrixComplexityLean.SeedEncodingCost

/-! # Calling a product program and checking every output entry -/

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


/-- A uniform bound on one rectangular multiplication, for every
wiring of its input ports into a register bank. -/
def Fast (R : Rules F) (p d q m n : ℕ) : Prop :=
  ∀ {I : Type} (P : Bank F I), Can.Constants P →
    ∀ (A : Fin p → Fin d → Signal F I) (B : Fin d → Fin q → Signal F I),
      (∀ i k, A i k ∈ P) → (∀ k j, B k j ∈ P) →
      Can R P m n (range fun z : Fin p × Fin q => fun x => ∑ k, A z.1 k x * B k z.2 x)

theorem dot_fast (R : Rules F) (d : ℕ) : Fast R 1 d 1 d (d*2) := by
  intro I P hc A B ha hb
  let f (x) := ∑ k, A 0 k x * B k 0 x
  have h : Can R P d (d*2) {f} := by
    simpa [size,f] using (Can.dot (R:=R) hc (A 0) (fun k => B k 0) (ha _) (fun k => hb _ _))
  apply h.select
  rintro _ ⟨⟨i,j⟩,rfl⟩
  have hi : i=0 := Subsingleton.elim _ _
  have hj : j=0 := Subsingleton.elim _ _
  subst i; subst j
  rfl

def pairBank (f g : J → Signal F I) : Bank F I := range f ∪ range g

theorem pairCheck [Fintype J] (x y : J → Signal F I) (H : (I → F) → Prop)
    (h : Can R (start F I) m n (pairBank x y)) (he : ∀ z, H z ↔ ∀ j, x j z=y j z) :
    Checks R m (n+size J) H := by
  rw [show H = (fun z => ∀ j, x j z=y j z) from funext fun z => propext (he z)]
  exact h.check x y (fun j => Or.inl ⟨j,rfl⟩) (fun j => Or.inr ⟨j,rfl⟩)

def testBank (f : (I → F) → XYZ p d q → F) :=
  pairBank (fun j x => claim (f x) j) (fun j x => prodVal (factors (f x)) j)

theorem Can.compute (z : (I → F) → XYZ p d q → F)
    (h : Can R (start F I) 0 l (LineBank z)) (hf : Fast R p d q m n) :
    Can R (start F I) m (l+n) (testBank z) := by
  let P := start F I ∪ LineBank z
  let A (i : Fin p) (k : Fin d) (x : I → F) := z x (.inl (.inl (i,k)))
  let B (k : Fin d) (j : Fin q) (x : I → F) := z x (.inl (.inr (k,j)))
  have ht := hf P (Can.initial.more subset_union_left) A B
    (fun i k => Or.inr ⟨.inl (.inl (i,k)),rfl⟩) (fun k j => Or.inr ⟨.inl (.inr (k,j)),rfl⟩)
  rw [← Nat.zero_add m]
  apply h.after
  apply ht.keep.select
  rintro _ (⟨i,rfl⟩|⟨j,rfl⟩)
  · exact Or.inl (Or.inr ⟨.inr i,rfl⟩)
  exact Or.inr ⟨j,rfl⟩

theorem checkEncoded (z : (I → F) → XYZ p d q → F)
    (h : Can R (start F I) 0 l (LineBank z)) (hf : Fast R p d q m n) :
    Checks R m (l+n+size (Zed p q)) (fun x => Correct (z x)) :=
  pairCheck _ _ _ (h.compute z hf) (fun x => funext_iff)

end Construction

end Machines

end MatrixComplexity.LimitedRandomness
