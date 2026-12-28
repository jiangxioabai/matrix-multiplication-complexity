import MatrixComplexityLean.CircuitFiniteOperations
import MatrixComplexityLean.RectangularRankProgramGrowth
import MatrixComplexityLean.DeltaRankSymmetry
import MatrixComplexityLean.GrowthCalculus

/-!
# Rectangular matrix products on arbitrary finite ports

A single rank decomposition supplies all cyclic rotations of the
multiplication problem. The size budget is uniform over restrictions
of all three index sets and over any wiring into an outer program.
-/

noncomputable section

namespace MatrixComplexity.CircuitWork

open DeltaRule DeltaRule.RectangularRankPowerProgram
open Filter AsymptoticCosts

variable {u v w r k m p n s t : ℕ}

abbrev ProductIn (I J K : Type) := (I × J) ⊕ (J × K)

def matrixMap (I J K : Type) [Fintype J] (x : Data (ProductIn I J K)) (ij : I × K) : ℝ :=
  ∑ j, x (.inl (ij.1,j)) * x (.inr (j,ij.2))

structure Provides (m p n w : ℕ) : Prop where
  get : ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K],
    Fintype.card I ≤ m → Fintype.card J ≤ p → Fintype.card K ≤ n → DF (matrixMap I J K) w

theorem Provides.call {X R I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (hp : Provides m p n w) (hi : Fintype.card I ≤ m) (hj : Fintype.card J ≤ p)
    (hk : Fintype.card K ≤ n) {f : Data X → Data R} (hf : DF f s)
    (a : I → J → R) (b : J → K → R) :
    DF (fun z (ik : I × K) => ∑ j, f z (a ik.1 j) * f z (b j ik.2)) (s+w) :=
  (hf.view (Sum.elim (fun q : I × J => a q.1 q.2) (fun q : J × K => b q.1 q.2))).thenDo
    (hp.get hi hj hk)

theorem Provides.mono (h : Provides m p n w) (hw : w ≤ t) : Provides m p n t :=
  ⟨fun hi hj hk => (h.get hi hj hk).mono hw⟩

theorem Provides.restrict (h : Provides m p n w) (hi : u ≤ m) (hj : v ≤ p) (hk : t ≤ n) :
    Provides u v t w :=
  ⟨fun a b c => h.get (a.trans hi) (b.trans hj) (c.trans hk)⟩

theorem naiveProvides (m p n : ℕ) : Provides m p n (m*n*(p*2)) := by
  constructor
  intro I J K _ _ _ hi hj hk
  have H := df_dot (fun (q : I × K) (j : J) => Sum.inl (q.1,j) : I × K → J → ProductIn I J K)
    (fun q j => Sum.inr (j,q.2))
  rw [Fintype.card_prod] at H
  exact H.mono (Nat.mul_le_mul (Nat.mul_le_mul hi hk) (Nat.mul_le_mul_right _ hj))

theorem provides_of_fin (h : DF (matrixMap (Fin m) (Fin p) (Fin n)) w)
    (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
    (hi : Fintype.card I = m) (hj : Fintype.card J = p) (hk : Fintype.card K = n) :
    DF (matrixMap I J K) w := by
  subst m; subst p; subst n
  let a := Fintype.equivFin I
  let b := Fintype.equivFin J
  let c := Fintype.equivFin K
  let ρ : ProductIn (Fin (Fintype.card I)) (Fin (Fintype.card J)) (Fin (Fintype.card K)) →
      ProductIn I J K := Sum.elim (fun q => .inl (a.symm q.1,b.symm q.2))
        (fun q => .inr (b.symm q.1,c.symm q.2))
  have hh := ((read true Set.univ ρ).thenDo h).view (fun q : I × K => (a q.1,c q.2))
  rw [zero_add] at hh
  apply hh.congr
  intro x q
  simp only [matrixMap, ρ, Sum.elim_inr, Sum.elim_inl, Equiv.symm_apply_apply]
  exact Equiv.sum_comp b.symm (fun j => x (.inl (q.1,j)) * x (.inr (j,q.2)))

def powerCost (u v w r k : ℕ) := (1+3*k*(u*v+v*w+u*w))*r^k

theorem powerProvides (D : RectangularDecomposition u v w r) (hu : u*v ≤ r) (hv : v*w ≤ r)
    (hw : u*w ≤ r) (k : ℕ) : Provides (u^k) (v^k) (w^k) (powerCost u v w r k) := by
  constructor
  intro I J K _ _ _ hi hj hk
  apply provides_of_fin _ I J K rfl rfl rfl
  apply df_code (c := restrictThree D hi hj hk)
  · exact restrictThree_divisionFree _ _ _ _
  · intro x
    funext q
    rw [restrictThree_correct, Matrix.mul_apply]
    rfl
  · rw [restrictThree_arithmeticCount]
    simpa only [RankProductProgram.pairCardSum, Fintype.card_prod, Fintype.card_fin, powerCost] using
      RankProductProgram.code_arithmeticCount_le_rank_power D (by simpa using hu)
        (by simpa using hv) (by simpa using hw) k

def Cyclic (m p w : ℕ) := Provides m p m w ∧ Provides p m m w ∧ Provides m m p w

def cyclicWork (m p : ℕ) := sInf {w | Cyclic m p w}

theorem cyclicWork_spec (m p : ℕ) : Cyclic m p (cyclicWork m p) := by
  apply csInf_mem (s := {w | Cyclic m p w})
  exact ⟨m*m*(p*2) + p*m*(m*2) + m*p*(m*2), (naiveProvides _ _ _).mono (by omega),
    (naiveProvides _ _ _).mono (by omega), (naiveProvides _ _ _).mono (by omega)⟩

theorem cyclicWork_power (D : Decomposition u v r) (hu : u*v ≤ r) (hv : u*u ≤ r)
    (hm : m ≤ u^k) (hp : p ≤ v^k) :
    cyclicWork m p ≤ powerCost u v u r k := by
  have h' : v*u ≤ r := by rwa [Nat.mul_comm]
  have hr := powerProvides D hu h' hv k
  have hs := powerProvides (rotateRectangularCoefficients D) h' hv h' k
  have ht := powerProvides (rotateRectangularCoefficients (rotateRectangularCoefficients D)) hv hu hu k
  rw [show powerCost v u u r k = powerCost u v u r k by unfold powerCost; ring] at hs
  rw [show powerCost u u v r k = powerCost u v u r k by unfold powerCost; ring] at ht
  exact csInf_le (s := {w | Cyclic m p w}) (OrderBot.bddBelow _)
    ⟨hr.restrict hm hp hm,hs.restrict hp hm hm,ht.restrict hm hm hp⟩

end MatrixComplexity.CircuitWork
