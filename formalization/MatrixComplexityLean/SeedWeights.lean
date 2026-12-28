import MatrixComplexityLean.SeedPivots

/-! # Compatible integral weights for three matrix spaces -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

theorem separates {a b c d t : ℤ}
    (h : t*a+c=t*b+d) (hc : c-d<t) (hd : d-c<t) : a=b ∧ c=d := by
  have hp : 0 < t := by omega
  rcases lt_trichotomy a b with h'|h'|h'
  · have := mul_le_mul_of_nonneg_left (show a+1≤b by omega) hp.le
    nlinarith
  · subst b; exact ⟨rfl,by omega⟩
  · have := mul_le_mul_of_nonneg_left (show b+1≤a by omega) hp.le
    nlinarith

structure Weights (P D Q : Type) where
  a : P × D → ℤ
  b : D × Q → ℤ
  c : P × Q → ℤ
  ha : Function.Injective a
  hb : Function.Injective b
  hc : Function.Injective c
  cancel : ∀ i j k, a (i,k) + b (k,j) + c (i,j) = 0

theorem has_weights (P D Q : Type) [Fintype P] [Fintype D] [Fintype Q] :
    Nonempty (Weights P D Q) := by
  let t : ℤ := Fintype.card Q + 1
  let u : ℤ := Fintype.card D + 1
  let i (x : P) := ((Fintype.equivFin P x).val:ℤ)
  let k (x : D) := ((Fintype.equivFin D x).val:ℤ)
  let j (x : Q) := ((Fintype.equivFin Q x).val:ℤ)
  have hi : Function.Injective i := Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin P).injective)
  have hj : Function.Injective j := Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin Q).injective)
  have hk : Function.Injective k := Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin D).injective)
  have hq (a b : Q) : j a - j b < t := by unfold j t; omega
  have hd (a b : D) : k a - k b < u := by unfold k u; omega
  have ht : t ≠ 0 := by unfold t; omega
  have hu : u ≠ 0 := by unfold u; omega
  refine ⟨⟨fun x => t*(u*i x.1+k x.2),fun y => t*(-k y.1)+j y.2,
    fun z => -(t*(u*i z.1)+j z.2),?_,?_,?_,fun _ _ _ => by ring⟩⟩
  · intro a b h
    have hh := separates (mul_left_cancel₀ ht h) (hd _ _) (hd _ _)
    exact Prod.ext (hi hh.1) (hk hh.2)
  · intro a b h
    have hh := separates h (hq _ _) (hq _ _)
    exact Prod.ext (hk (neg_injective hh.1)) (hj hh.2)
  · intro a b h
    have hh := separates (neg_injective h) (hq _ _) (hq _ _)
    exact Prod.ext (hi (mul_left_cancel₀ hu hh.1)) (hj hh.2)

end MatrixComplexity.LimitedRandomness
