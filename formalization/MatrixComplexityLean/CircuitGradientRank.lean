import MatrixComplexityLean.CircuitFiniteOperations
import MatrixComplexityLean.VerificationReverseGradient

/-!
# Tensor rank by a seeded reverse pass and a mixed derivative

The scalar program vanishes when the test variables are zero. A single
comparison with the constant minus one therefore seeds its reverse pass
by exactly one there. This directly compiles the partial derivatives
needed by the bilinear rank bound, without forming a Jacobian.
-/

noncomputable section

namespace MatrixComplexity.CircuitWork

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler
open MatrixProductVerification.ReverseChain BilinearAlgorithms
open Set

variable {X I J K : Type*} {s : ℕ}

theorem nonlinear_le {n : ℕ} (P : Program X n) : P.nonlinearCount ≤ P.arithmeticCount := by
  induction P with
  | empty => exact le_rfl
  | push prev g ih =>
    rw [Program.nonlinearCount, Program.arithmeticCount]
    apply Nat.add_le_add ih
    cases g <;> simp [Gate.nonlinearCost, Gate.arithmeticCost]

theorem rank_mono {T : I × J × K → ℝ} {r : ℕ} (h : CoefficientRankAtMost T r) (hrs : r ≤ s) :
    CoefficientRankAtMost T s := by
  obtain ⟨ι,S,a,b,c,hc,he⟩ := h
  exact ⟨ι,S,a,b,c,hc.trans hrs,he⟩

def plane (l : X → I → ℝ) (r : X → J → ℝ) (i : I) (j : J) (u w : ℝ) : Data X :=
  fun x => 0 + u * l x i + w * r x j

def axis [DecidableEq X] (x : Data X) (k : X) (t : ℝ) : Data X :=
  fun i => x i + t * (Pi.single k 1 : Data X) i

theorem gradient_rank [Fintype X] [DecidableEq X] (F : Data X → ℝ)
    (l : X → I → ℝ) (r : X → J → ℝ) (port : K → X) (G : I → J → K → ℝ → ℝ → ℝ)
    (hc : DF (fun x (_ : Unit) => F x) s)
    (h0 : ∀ i j u w, F (plane l r i j u w) = 0)
    (hd : ∀ i j k u w, HasDerivAt (fun t => F (axis (plane l r i j u w) (port k) t))
      (G i j k u w) 0) :
    CoefficientRankAtMost (fun e : I × J × K => deriv (leftSlope (G e.1 e.2.1 e.2.2)) 0) (6*s) := by
  obtain ⟨c,hw,hdf,hv⟩ := hc
  let d := c.constantWire (-1)
  let tests := [(d.port (some ()),d.port none)]
  have reg (x : Data X) : d.program.StandardRegularAt x := by
    change (c.constantWire (-1)).RegularAt x
    rw [Code.regularAt_constantWire]
    exact (hv _ trivial).1
  have H := coefficientRankAtMost_equalityGradient_mixedDerivative d.program tests
    (fun _ => 0) l r port (reg _)
  have hpot (x : Data X) : d.program.equalityPotential tests x = (F x - (-1)) ^ 2 / 2 := by
    change ((d.value x (some ()) - d.value x none)^2 + 0) / 2 = _
    simp only [d, Code.value_constantWire_old, Code.value_constantWire_new, (hv x trivial).2, add_zero]
  have hg (i : I) (j : J) (k : K) (u w : ℝ) :
      d.program.equalityGradient tests (plane l r i j u w) (port k) = G i j k u w := by
    let x := plane l r i j u w
    have he := d.program.hasDerivAt_equalityPotential tests x (Pi.single (port k) 1) (reg _)
    have hs : dot (d.program.equalityGradient tests x) (Pi.single (port k) 1) =
        d.program.equalityGradient tests x (port k) := by
      rw [dot, Fintype.sum_eq_single (port k)]
      · simp
      · intro t ht; simp [Pi.single_eq_of_ne ht]
    rw [hs] at he
    simp only [hpot] at he
    have h := (((hd i j k u w).sub_const (-1)).pow 2).div_const 2
    have hh := he.unique h
    have hz : axis x (port k) 0 = x := by funext; simp [axis]
    change axis (plane l r i j u w) (port k) 0 = _ at hz
    dsimp only [x] at hz
    rw [hz, h0] at hh
    simpa [x] using hh
  have heq : (fun e : I × J × K => deriv (leftSlope fun u w => d.program.equalityGradient tests
      (fun x => 0 + u*l x e.1 + w*r x e.2.1) (port e.2.2)) 0) =
      (fun e : I × J × K => deriv (leftSlope (G e.1 e.2.1 e.2.2)) 0) := by
    funext e
    exact congrArg (fun f => deriv (leftSlope f) 0) (funext fun u => funext fun w => hg e.1 e.2.1 e.2.2 u w)
  rw [heq] at H
  apply rank_mono H
  apply Nat.mul_le_mul_left
  exact (nonlinear_le d.program).trans hw

end MatrixComplexity.CircuitWork
