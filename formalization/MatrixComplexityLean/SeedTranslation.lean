import MatrixComplexityLean.SeedSupport
import MatrixComplexityLean.SeedCorrection

/-! # Directional derivatives of translated product graphs -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

variable [Fintype P] [Fintype D] [Fintype Q]


def prodVal (x : Raw P D Q → K) (ij : P×Q) :=
  ∑ k, x (.inl (ij.1,k)) * x (.inr (k,ij.2))

def jacobian (x : Raw P D Q → K) : MapV K (Raw P D Q) (P×Q) where
  toFun := prod2 x
  map_add' f g := by ext; simp [prod2,add_mul,mul_add,Finset.sum_add_distrib]; ring
  map_smul' c f := by
    funext i
    simp only [prod2,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

def translate (x : Raw P D Q → K) (e : Mat K P Q) := Sum.elim x (prodVal x + e)
def graphPoint (x : Raw P D Q → K) := Sum.elim x (prodVal x)

theorem prodVal_diff (δ : Motion K) (x : Raw P D Q → K) :
    δ.vec (prodVal x) = jacobian x (δ.vec x) := by
  funext i
  change δ (∑ k, _) = prod2 x (δ.vec x) i
  rw [Motion.sum]
  exact Finset.sum_congr rfl fun _ _ => (Motion.mul _ _ _).trans (add_comm _ _)

theorem jacobian_diff (δ : Motion K) (x z : Raw P D Q → K) :
    δ.vec (jacobian x z) = jacobian x (δ.vec z) + prod2 (δ.vec x) z := by
  funext i
  change δ (prod2 x z i) = prod2 x (δ.vec z) i + prod2 (δ.vec x) z i
  unfold prod2
  rw [Motion.sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [Motion.vec_at,Motion.add,Motion.mul]
  ring

theorem translated_diff (δ : Motion K) (x : Raw P D Q → K) (e : Mat K P Q) :
    δ.vec (translate x e) = base (jacobian x) (δ.vec x) +
      zz (Raw P D Q) K (P×Q) (δ.vec e) := by
  rw [translate,Motion.vec_elim,Motion.vec_add,prodVal_diff]
  funext i
  cases i <;> simp [base,merge,zz]

theorem base_diff (δ : Motion K) (x z : Raw P D Q → K) :
    δ.vec (base (jacobian x) z) =
      base (jacobian x) (δ.vec z) + zz (Raw P D Q) K (P×Q) (prod2 (δ.vec x) z) := by
  change δ.vec (Sum.elim z (jacobian x z)) = _
  rw [Motion.vec_elim,jacobian_diff]
  funext i
  cases i <;> simp [base,merge,zz]

variable [RCLike F] {L : Lens F K}

theorem correct_coordinates {E : Energy K (Raw P D Q⊕P×Q)} {x : Raw P D Q → K}
    {e : Mat K P Q} {D₀ : Raw P D Q → Motion K}
    (hx : IdentityLimit L D₀ x) (he : Tiny L e) (h0 : ∀ i, RegularMotion L (D₀ i))
    (hs : ∀ u, TameVec L u → L.Small (dp E.g (base (jacobian x) u)))
    (hv : ∀ a, Varies E (Motion.combine D₀ a) ((Motion.combine D₀ a).vec (translate x e))) :
    Moving L E (jacobian x) prod2 := by
  refine ⟨hs,fun u hu => ?_⟩
  obtain ⟨a,ha,hc⟩ := hx.inverse hu
  have hδ := RegularMotion.combine h0 ha
  have h := hv a
  rw [translated_diff,hc] at h
  exact ⟨⟨_,hδ,_,he.derive hδ,fun w => by rw [base_diff,hc],h⟩⟩

end MatrixComplexity.LimitedRandomness
