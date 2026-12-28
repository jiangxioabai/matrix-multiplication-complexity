import MatrixComplexityLean.TrafficSigns
import Mathlib.LinearAlgebra.Vandermonde

/-! # Separating independent products by exponential interpolation -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {G : ℕ}
abbrev Bank (G s : ℕ) := Site G s s ⊕ (Site G s s ⊕ Site G s s)
abbrev Qry (G s : ℕ) := Fin G × Fin s
abbrev Key (G s : ℕ) := Fin G × Fin s × Bool × Bool
abbrev Slot (s : ℕ) := Unit ⊕ Fin s ⊕ Fin s

structure Layout (G s n d : ℕ) where
  q : Qry G s ↪ Fin n
  k : Key G s ↪ Fin n
  u : Slot s ↪ Fin d

def Xc (z : Data (Bank G s)) (g : Fin G) (i j : Fin s) := z (.inl (g,i,j))
def Zc (z : Data (Bank G s)) (g : Fin G) (j c : Fin s) := z (.inr (.inl (g,j,c)))
def Yc (z : Data (Bank G s)) (g : Fin G) (i c : Fin s) := z (.inr (.inr (g,i,c)))

def mix (z : Data (Bank G s)) (k : Fin G) (j c : Fin s) :=
  ((Matrix.vandermonde (fun g : Fin G => Real.exp g.val))⁻¹ *ᵥ (fun g => Zc z g j c)) k

theorem mix_add (z z' : Data (Bank G s)) (k : Fin G) (j c : Fin s) :
    mix (z+z') k j c = mix z k j c + mix z' k j c :=
  congrFun (Matrix.mulVec_add _ (fun g => Zc z g j c) (fun g => Zc z' g j c)) k

theorem unmix (z : Data (Bank G s)) (g : Fin G) (j c : Fin s) :
    ∑ k : Fin G, Real.exp (g.val * (k.val:ℝ)) * mix z k j c = Zc z g j c := by
  let v : Fin G → ℝ := fun g => Real.exp g.val
  have h : Function.Injective v := by
    intro g k he
    exact Fin.ext (by exact_mod_cast Real.exp_injective he)
  have he : Matrix.vandermonde v *ᵥ (fun k => mix z k j c) = (fun g => Zc z g j c) := by
    unfold mix
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (Matrix.det_vandermonde_ne_zero_iff.mpr h)),Matrix.one_mulVec]
  have h' := congrFun he g
  simpa [Matrix.mulVec,dotProduct,Matrix.vandermonde_apply,v,← Real.exp_nat_mul,mul_comm]
    using h'

def fill (e : I ↪ J) (p : Data I) : Data J := Function.extend e p (fun _ => 0)
@[simp] theorem fill_hit (e : I ↪ J) (p : Data I) (i : I) : fill e p (e i) = p i :=
  e.injective.extend_apply _ _ _
theorem fill_off (e : I ↪ J) (p : Data I) {j : J} (h : j ∉ range e) : fill e p j = 0 :=
  Function.extend_apply' _ _ _ h
theorem fill_add (e : I ↪ J) (p q : Data I) :
    fill e (p+q) = fill e p + fill e q := by
  funext j
  by_cases h : j ∈ range e
  · obtain ⟨i,rfl⟩ := h; simp
  · simp [fill_off _ _ h]

theorem layouts (hq : G*(4*s) ≤ n) (hu : 1+s+s ≤ d) : Nonempty (Layout G s n d) := by
  have hq' : G*s ≤ n := (Nat.mul_le_mul_left G (show s ≤ 4*s by omega)).trans hq
  obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le (α:=Qry G s) (β:=Fin n)
    (by simpa [Qry] using hq')
  obtain ⟨k⟩ := Function.Embedding.nonempty_of_card_le (α:=Key G s) (β:=Fin n)
    (by simpa [Key,show s*(2*2)=4*s by ring] using hq)
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le (α:=Slot s) (β:=Fin d)
    (by simpa [Slot,add_assoc] using hu)
  exact ⟨q,k,u⟩

end MatrixComplexity.Communication
