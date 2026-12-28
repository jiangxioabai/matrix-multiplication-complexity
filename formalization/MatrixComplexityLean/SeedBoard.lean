import MatrixComplexityLean.SeedDyadic
import MatrixComplexityLean.SeedPrice

/-! # Eliminating losses by powers of arbitrary coordinate boards -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

theorem overhead (q k : ℕ) (hk : 0 < k) :
    (2:ℝ) * (q*k+1) * 4 ≤ ((k:ℝ)+1)^(8*(q+1)+1) := by
  have h1 : 8*(q+1) ≤ (k+1)^(8*(q+1)) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have h : 2*(q*k+1)*4 ≤ (k+1)^(8*(q+1)+1) := by
    rw [pow_succ]
    exact le_trans (b:=8*(q+1)*(k+1)) (by nlinarith) (Nat.mul_le_mul_right _ h1)
  exact_mod_cast h

theorem Board.price [RCLike F] [Fintype P] [Fintype D] [Fintype Q]
    {E : Finset (P×Q)} (h : Board F D E r) (he : 0 < E.card) (hd : 0 < Fintype.card D) :
    phi (Fintype.card P) (Fintype.card D) (Fintype.card Q) E.card ≤ r := by
  let p := Fintype.card P
  let d := Fintype.card D
  let q := Fintype.card Q
  have hs : E.card ≤ p*q := (Finset.card_le_univ _).trans_eq (Fintype.card_prod _ _)
  have hpos := Nat.pos_of_mul_pos_right (he.trans_le hs)
  have hq := Nat.pos_of_mul_pos_left (he.trans_le hs)
  apply BatchedTop1.remove_overhead (Real.exp_pos _) (Nat.cast_nonneg _) (8*(q+1)+1)
  intro k hk
  obtain ⟨X,Y,Z,fx,fy,fz,H,hx,hy,hz,hh,hH⟩ := h.powers hk
  letI := fx
  letI := fy
  letI := fz
  have h0 : 0 < H.card := hh.symm ▸ pow_pos he _
  have h1 : Fintype.card Z < 2^(q*k+1) := by
    rw [hz,pow_succ,pow_mul]
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (show q ≤ 2^q from Nat.lt_two_pow_self.le) _)
      (by have hgood : 0 < (2^q)^k := by positivity
          omega)
  obtain ⟨u,v,hu,hv,hu',hv',hl,hf⟩ := hH.dyadic h0 h1 (by omega)
  have hs' := phi_cmp (x:=Fintype.card X) (y:=Fintype.card Y) (z:=Fintype.card Z)
    (a:=u) (b:=v) (t:=H.card) (L:=2*((q:ℝ)*k+1))
    (by exact_mod_cast (show 0 < Fintype.card Y by rw [hy]; exact pow_pos hd _))
    (by exact_mod_cast hu) (by exact_mod_cast hv) (by exact_mod_cast hu') (by exact_mod_cast hv')
    (by exact_mod_cast h0)
    (by exact_mod_cast ((Finset.card_le_univ H).trans_eq (Fintype.card_prod X Z)))
    (by nlinarith [Nat.cast_nonneg (α:=ℝ) (q*k)]) (by exact_mod_cast hl)
  have ht := hs'.trans (mul_le_mul_of_nonneg_left
    (hf.lower hu (by rw [hy]; exact pow_pos hd _) hv) (by positivity))
  rw [hx,hy,hz,hh,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,
    phi_scale_nat (by exact_mod_cast hpos) (by exact_mod_cast hd)
      (by exact_mod_cast hq) (by exact_mod_cast he),← mul_assoc] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (overhead q k hk) (by positivity))

end MatrixComplexity.LimitedRandomness
