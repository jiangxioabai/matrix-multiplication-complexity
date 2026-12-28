import MatrixComplexityLean.SeedCompare
import Mathlib.NumberTheory.Bertrand
import Mathlib.LinearAlgebra.Vandermonde

/-! # Small integral weights and an invertible modular evaluation matrix -/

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


structure Nodes (A : Type) [Fintype A] where
  prime : ℕ
  good : Nat.Prime prime
  small : prime ≤ 2*size A
  node : A → ZMod prime
  distinct : Function.Injective node

variable [Fintype A]

theorem has_nodes (A : Type) [Fintype A] [Nonempty A] : Nonempty (Nodes A) := by
  obtain ⟨n,hn,hs,ht⟩ := Nat.exists_prime_lt_and_le_two_mul (size A) Fintype.card_pos.ne'
  let i := Fintype.equivFin A
  have he (x : A) : (i x).val+1 < n := Nat.lt_of_le_of_lt (i x).isLt hs
  refine ⟨⟨n,hn,ht,fun x => ↑((i x).val+1),?_⟩⟩
  intro x y h
  have hc := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (he x),ZMod.val_natCast_of_lt (he y)] at hc
  exact i.injective (Fin.ext (Nat.succ.inj hc))

variable (N : Nodes A)

instance Nodes.ne : NeZero N.prime := ⟨N.good.ne_zero⟩

def Nodes.power (i : A) (r : ℕ) := (N.node i ^ r).val

theorem Nodes.residue (i : A) (r : ℕ) : (N.power i r : ZMod N.prime) = N.node i ^ r :=
  ZMod.natCast_zmod_val _

def bits (s : ℕ) := (2*s).log2+1

theorem Nodes.lt (i : A) (r : ℕ) : N.power i r < 2^bits (size A) :=
  (ZMod.val_lt _).trans_le (N.small.trans Nat.lt_log2_self.le)

theorem Nodes.independent (row : Fin k → A) (hi : Function.Injective row)
    (w : A → Fin k → ℕ)
    (hw : ∀ i j, (w i j : ZMod N.prime) = N.node i ^ (j:ℕ)) :
    (Matrix.of fun i j => (w (row i) j : F)).det ≠ 0 := by
  haveI : Fact (Nat.Prime N.prime) := ⟨N.good⟩
  let M : Matrix (Fin k) (Fin k) ℤ := Matrix.of (fun i j => (w (row i) j : ℤ))
  have hu : (Int.castRingHom (ZMod N.prime)).mapMatrix M =
      Matrix.vandermonde (N.node ∘ row) := by
    ext i j
    change ((↑(w (row i) j) : ℤ) : ZMod N.prime) = _
    rw [Int.cast_natCast,hw]; rfl
  have he : M.det ≠ 0 := by
    intro h
    apply (Matrix.det_vandermonde_ne_zero_iff.mpr (N.distinct.comp hi))
    rw [← hu,← RingHom.map_det,h,map_zero]
  have hf : (Int.castRingHom F).mapMatrix M = Matrix.of fun i j => (w (row i) j : F) := by
    ext i j
    exact Int.cast_natCast _
  rw [← hf,← RingHom.map_det]
  exact Int.cast_ne_zero.mpr he

end Construction

end Machines

end MatrixComplexity.LimitedRandomness
