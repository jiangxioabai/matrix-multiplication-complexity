import MatrixComplexityLean.SeedLinearization
import MatrixComplexityLean.SeedEnergy

/-! # Motion laws of actual nonlinear gates and equality differences -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

namespace Straight

variable [Field F] {T : Type} [Fintype T]
variable (S : Straight F I T m) (σ : F →+* K) (o : Alphabet K)

variable {S σ o} {x : I → K} {δ : Motion K} (h : S.valid σ o x)
    (hf : S.Fixed σ δ) (hc : Compatible o δ)

include h hf hc in
theorem motion_output (i : Fin m) :
    let y := S.run σ o x
    (S.gate i).op.linear ((S.gate i).left.app σ y) ((S.gate i).right.app σ y)
      (y (.inr i)) (δ ((S.gate i).left.app σ y)) (δ ((S.gate i).right.app σ y))
      (δ (y (.inr i))) = 0 :=
  Op.differential (h i) (S.out σ o x i) hc

include hf hc in
theorem motion_run :
    δ.vec (S.run σ o x) = (S.system σ o x h).U (δ.vec x) := by
  let M := S.system σ o x h
  have he : M.A (δ.vec (S.run σ o x)) = 0 := by
    funext i
    have hu := motion_output h hf hc i
    dsimp only at hu
    rw [(hf.gates i).1.app,(hf.gates i).2.app] at hu
    exact hu
  have e := M.decompose (δ.vec (S.run σ o x))
  rw [he,map_zero,add_zero] at e
  exact e.symm

include hf in
theorem move_first (z : Reg I m → K) (i : Fin m) :
    δ (S.firstRows σ z i) = S.firstRows σ (δ.vec z) i := by
  cases e : (S.gate i).op <;>
    simp [firstRows,Op.fst,e,(hf.gates i).1.lin]

include hf in
theorem move_second (z : Reg I m → K) (i : Fin m) :
    δ (S.secondRows σ z i) = S.secondRows σ (δ.vec z) i := by
  cases e : (S.gate i).op <;>
    simp [secondRows,Op.snd,e,(hf.gates i).1.lin,(hf.gates i).2.lin]

variable [CharZero K]

include hf hc in
theorem motion_coeff (i : Fin m) :
    δ ((S.system σ o x h).coeff i) =
    (S.system σ o x h).slope (δ.vec x) i * (S.system σ o x h).coeff i := by
  have he := Op.factor_change (motion_output h hf hc i)
  rw [Implicit.slope,← motion_run h hf hc]
  rw [(hf.gates i).1.app] at he
  exact he

include hf hc in
theorem along :
    (S.system σ o x h).Along δ (δ.vec x) (S.res σ o x) := by
  constructor
  · intro z; rfl
  · intro z; exact funext fun i => (hf.tests i).lin _
  · rw [← motion_run h hf hc]
    exact funext fun i => (hf.tests i).app _
  · intro z
    rw [← motion_run h hf hc]
    funext i
    have he := Op.change (motion_output h hf hc i) ((S.gate i).left.lin σ z)
      ((S.gate i).right.lin σ z) (z (.inr i))
    rw [(hf.gates i).1.lin,(hf.gates i).2.lin,(hf.gates i).1.app,(hf.gates i).2.app] at he
    exact he
  · intro z v i
    let M := S.system σ o x h
    have hl (u : Reg I m → K) : δ (M.L u i) = M.L (δ.vec u) i := move_first hf _ _
    have hr (u : Reg I m → K) : δ (M.B u i) = M.B (δ.vec u) i := move_second hf _ _
    have hm : δ (M.coeff i) = M.slope (δ.vec x) i * M.coeff i := motion_coeff h hf hc i
    change δ (M.second z v i) = M.second (δ.vec z) v i + M.second z (δ.vec v) i +
      M.slope (δ.vec x) i * M.second z v i
    simp only [Implicit.second,quadratic,δ.mul,δ.add,hm,hl,hr]
    ring

end Straight

end MatrixComplexity.LimitedRandomness
