import MatrixComplexityLean.SeedThreshold
import MatrixComplexityLean.SeedConcatenate
import MatrixComplexityLean.SeedComplexJoint

/-! # Simultaneous finite-size bounds for an expensive accepting trace -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Deck
variable [RCLike F] {R : Rules F} [Fintype A] [Fintype I] [Fintype J]
  {c ε : ℝ} {u : XY p d q → F} {x : XYZ p d q → F}

variable {D : Deck A F p d q} {w : Law A}

open Geometry

def capped (p d q k : ℕ) := reduced p d q (target p q k)

structure Expensive (p d q k m : ℕ) : Prop where
  inner : d ≤ m
  third : target p q k ≤ 3*m
  full : rho p d q ≤ 4*k*(m:ℝ)
  measured : phi p d q (capped p d q k) ≤ 72*(m:ℝ)
  shape : Directions p d q k m

def ComplexCost (p d q k m : ℕ) :=
  phi p d q (target p q k) ≤ 2*(m:ℝ)

theorem max_cost {M N : A → ℕ} {S : Family A p d q M N}
    (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) (hk : 0 < size A)
    (h : Family.Identifying S) : ∃ i, Expensive p d q (size A) (M i) := by
  haveI : Nonempty A := Fintype.card_pos_iff.mp hk
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ M Finset.univ_nonempty
  have hb (j) : M j ≤ M i := hi j (Finset.mem_univ _)
  have hv := direction_lower top hp hq h hb
  obtain ⟨a,ha,hs⟩ := Family.joint_recovery hardy top hp hd hq h
  obtain ⟨j,hj⟩ := pigeon _ (Nat.mul_pos hp hq) ha
  have hl := (target_le hk).mpr hj
  have ht := target_pos hp hq hk
  have he := hs j
  refine ⟨i,hv.cost,hl.trans (he.2.1.trans (Nat.mul_le_mul_left _ (hb j))),?_,?_,hv⟩

  · apply (Family.enumeration hardy top hp hd hq h).trans
    have hh : (∑ j, (M j:ℝ)) ≤ ∑ _ : A, (M i:ℝ) :=
      Finset.sum_le_sum fun j _ => by exact_mod_cast hb j
    simpa [size,mul_assoc] using mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4)
  · have h0 : (1:ℝ) ≤ capped p d q (size A) :=
      reduced_one (by exact_mod_cast hd) (by exact_mod_cast ht)
    have hh : phi p d q (capped p d q (size A)) ≤ phi p d q (reduced p d q (a j)) :=
      phi_mono (by exact_mod_cast hp) (by exact_mod_cast hd) (by exact_mod_cast hq)
      h0 (reduced_mono (by positivity) (by positivity) (by positivity) (by exact_mod_cast hl))
    exact hh.trans ((he.2.2 (ht.trans_le hl)).trans (by gcongr; exact hb j))

open Holomorphic

theorem complex_cost {M N : A → ℕ} {u : XY p d q → ℂ}
    {H : Collection complexOps A p d q N M}
    (hardy : HardyCoordinates complexOps) (ho : LocalOpen) (cut : Hyperplane)
    (inter : Intersection)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) (hk : 0 < size A)
    (h : Isolates complexOps H u) : ∃ i, ComplexCost p d q (size A) (M i) := by
  obtain ⟨a,ha,he⟩ := Holomorphic.joint hardy ho cut inter hp hd hq H
    (h.mono fun _ h => h.1) h.self_of_nhds.2
  obtain ⟨j,hj⟩ := pigeon _ (Nat.mul_pos hp hq) ha
  have hl := (target_le hk).mpr hj
  have ht := target_pos hp hq hk
  refine ⟨j,le_trans ?_ (he j (ht.trans_le hl))⟩
  exact phi_mono (by exact_mod_cast hp) (by exact_mod_cast hd) (by exact_mod_cast hq)
    (by exact_mod_cast ht) (by exact_mod_cast hl)

end Deck

end Machines

end MatrixComplexity.LimitedRandomness
