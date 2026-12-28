import MatrixComplexityLean.ClippingRatioRecovery
import MatrixComplexityLean.CircuitLocalRank
import MatrixComplexityLean.CoefficientAsymptoticSum

/-!
# Recovering independent products in both aspect ratios

The wide case transposes the selected outputs. Its pure right-hand
quadratic term then disappears in the mixed coefficient.
-/

noncomputable section

namespace MatrixComplexity.PerExampleGradientClipping.Marked

open CircuitWork BilinearAlgorithms DeltaRule Set
open scoped Matrix

variable {m n L T d s : ℕ}

def impulse (p : Block m n L) (e : Fin m) : Mat n L :=
  if p.1 = e then Matrix.single p.2.1 p.2.2 1 else 0

def left (p : Block m n L) : Data (Free m n L) :=
  Sum.elim (Sum.elim (fun a => impulse p a.1 a.2.1 a.2.2) (fun _ => 0)) (fun _ => 0)
def right (p : Block m L n) : Data (Free m n L) :=
  Sum.elim (Sum.elim (fun _ => 0) (fun a => impulse p a.1 a.2.1 a.2.2)) (fun _ => 0)

theorem pulse_product (p : Block m n L) (q : Block m L n) (o : Block m n n) :
    (impulse p o.1 * impulse q o.1) o.2.1 o.2.2 =
      batchProductCoefficients m n L n (p,q,o) := by
  by_cases h : p.1=o.1
  · by_cases h' : q.1=o.1
    · simpa only [impulse,h,h',if_true,batchProductCoefficients,independentCopies,and_self] using
        matrix_unit_product p.2 q.2 o.2
    · simp [impulse,batchProductCoefficients,independentCopies,h,h',Ne.symm h']
  · simp [impulse,batchProductCoefficients,independentCopies,h]

theorem at_slice (z : Data (Free m n L)) (p : Block m n L) (q : Block m L n)
    (e : Fin m) (x y : ℝ) :
    let w := slice z (left p) (right q) x y
    A w e = A z e + x • impulse p e ∧ B w e = B z e + y • impulse q e ∧ Z w e = Z z e := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> simp [A,B,Z,slice,left,right]

theorem tall_rank {V : Set (Data (Free m n L))} (ho : IsOpen V) (hv : V.Nonempty)
    (hc : EAC V (recovered (I := Fin n) (fun a b => a*b) (fun _ _ => 1)) s) :
    CoefficientRankAtMost (batchProductCoefficients m n L n) (2*s) := by
  apply affine_rank ho hv hc left right
  intro z p q o
  let e := o.1
  let i := o.2.1
  let j := o.2.2
  refine ⟨fun y => (A z e * (B z e + y • impulse q e) + Z z e) i j,
    (impulse p e * B z e) i j,?_⟩
  intro x y
  obtain ⟨ha,hb,hz⟩ := at_slice z p q o.1 x y
  rw [recovered,H,ha,hb,hz,Matrix.transpose_one,Matrix.one_mul,Matrix.one_mul,
    tall_recovered_affine_slice,← pulse_product]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,e,i,j]

theorem wide_rank {V : Set (Data (Free m n L))} (ho : IsOpen V) (hv : V.Nonempty)
    (hc : EAC V (recovered (I := Fin L) (fun a _ => aᵀ) (fun _ b => b)) s) :
    CoefficientRankAtMost (batchProductCoefficients m n L n) (2*s) := by
  have h := hc.view (fun p : Block m n n => (p.1,p.2.2,p.2.1))
  apply affine_rank ho hv h left right
  intro z p q o
  let e := o.1
  let i := o.2.1
  let j := o.2.2
  refine ⟨fun y => ((B z e + y • impulse q e)ᵀ * ((A z e)ᵀ + (B z e + y • impulse q e)*Z z e)) j i,
    (impulse p e * B z e) i j,?_⟩
  intro x y
  obtain ⟨ha,hb,hz⟩ := at_slice z p q o.1 x y
  simp only [recovered,H,ha,hb,hz]
  rw [wide_recovered_affine_slice,← pulse_product]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.transpose_apply,e,i,j]

/-- Finite extraction, without an additive loss, on the strictly clipped family. -/
theorem direct_sum [NeZero d] (h : Solves (active m T d) (first m T d) s)
    (hm : 1 ≤ m) (ht : 4 ≤ T) (hd : 4 ≤ d) :
    CoefficientRankAtMost (batchProductCoefficients m (min T d/4) (max T d/4) (min T d/4))
      (44*s) := by
  rcases le_total d T with hdt|htd
  · rw [min_eq_right hdt,max_eq_left hdt]
    obtain ⟨ht',hd'⟩ := tall_dimension_budget hdt hd
    obtain ⟨hs,hc⟩ := charge_ratios h hm (n := d/4) (by omega) (by omega) (by omega)
    obtain ⟨V,ho,hv,hw⟩ := recover _ _ (tall h ht' hd') hs hc
    exact rank_mono (tall_rank ho hv hw) (by omega)
  · rw [min_eq_left htd,max_eq_right htd]
    obtain ⟨ht',hd',hn⟩ := wide_dimension_budget htd ht
    obtain ⟨hs,hc⟩ := charge_ratios h hm (n := T/4) (by omega) (by omega) (by omega)
    obtain ⟨V,ho,hv,hw⟩ := recover _ _ (wide h ht' hd' hn) hs hc
    exact rank_mono (wide_rank ho hv hw) (by omega)

end MatrixComplexity.PerExampleGradientClipping.Marked
