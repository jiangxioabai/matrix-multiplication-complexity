import MatrixComplexityLean.SeedFast
import MatrixComplexityLean.SeedWeighted

/-! # Using one or more distinct nodes on a single seed -/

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


variable [Fintype A] (L : Split p a r) (M : Split q b s)
  (N : Nodes (A × Fin k)) (i : A)

def cost (p d q l r s t n : ℕ) :=
  t*(encWork p d q l+n)+t*(r*s)

def passes (x : XYZ p d q → F) := ∀ j, Correct (shrink L M x N (i,j))

theorem verify (hf : Fast R r d s m n) :
    Checks R (k*m) (cost (a*r) d (b*s) (bits (size (A × Fin k))) r s k n)
      (fun x : XYZ p d q → F => passes L M N i x) := by
  let l := bits (size (A × Fin k))
  let z (j : Fin k) (x : XYZ p d q → F) := shrink L M x N (i,j)
  have he (j : Fin k) : Can R (start F (XYZ p d q)) 0 (encWork (a*r) d (b*s) l)
      (LineBank (z j)) := encode_cost L M d (h:=N.left (i,j)) (g:=N.right a (i,j)) (fun u => N.lt _ _) (fun v => N.lt _ _)
  let f (t : Fin k × Zed r s) (x) := claim (z t.1 x) t.2
  let g (t : Fin k × Zed r s) (x) := prodVal (factors (z t.1 x)) t.2
  have hc := Can.many (fun j => testBank (z j)) Finset.univ
    (fun j _ => (he j).compute _ hf)
  simp only [Finset.card_univ,Fintype.card_fin] at hc

  have ht : Can R (start F (XYZ p d q)) (k*m) (k*(encWork (a*r) d (b*s) l+n))
      (pairBank f g) := by
    apply hc.select
    rintro _ (⟨⟨j,v⟩,rfl⟩|⟨⟨j,v⟩,rfl⟩)
    · exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_univ _,Or.inl ⟨v,rfl⟩⟩⟩
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_univ _,Or.inr ⟨v,rfl⟩⟩⟩
  have hy (x) : passes L M N i x ↔ ∀ t, f t x=g t x :=
    ⟨fun h t => congrFun (h t.1) t.2,fun h j => funext fun v => h (j,v)⟩
  simpa only [l,cost,size,Zed,Fintype.card_prod,Fintype.card_fin] using
    pairCheck f g _ ht hy

theorem passes_correct {x : XYZ p d q → F} (hx : Correct x) : passes L M N i x :=
  fun _ => correct_encoded _ _ _ _ _ hx

theorem detects {x : XYZ p d q → F} (T : Finset A)
    (hp : ∀ i ∈ T, passes L M N i x) (hc : a*b ≤ k*T.card) : Correct x := by
  apply correct_recovered L M x N (T:=T ×ˢ Finset.univ)
  · simpa [mul_comm k] using hc
  exact fun t ht => hp _ (Finset.mem_product.mp ht).1 _

end Construction

end Machines

end MatrixComplexity.LimitedRandomness
