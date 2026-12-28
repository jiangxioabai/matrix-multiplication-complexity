import MatrixComplexityLean.HigherVariable
import MatrixComplexityLean.HigherRecover

/-! # From the crossing identity to a global algorithm at every admissible split -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open DeltaRule AsymptoticCosts
variable {a b c e r : ℝ} {M P N D : ℕ → ℕ}

def bill (b e r : ℝ) :=
  max (max (rankOmega (r+1) (e+b) (1-e+b)) (rankOmega (r+b) (e+1) (2-e)))
      (max (1+2*b+r+e) (2+b+r-e))

def B (b e : ℝ) := bill b e (Real.sqrt (b^2+e^2))

theorem expense (hb : 0 < b) (he : 0 < e) (he' : e < 1)
    (hr : 0 ≤ r) (hm : Growth M b) (hl : Growth P r) :
    NatUpper (fun n => crossWork n (M n) (side e n) (splitCount e n) (P n))
      (bill b e r) := by
  have hj : Growth (side e) e := side_growth he.le
  have hg := split_growth he.le he'
  have ht := Growth.nat
  have h₁ := variable_work (show 0 < r+1 by linarith) (by linarith : 0 < e+b)
    (by linarith : 0 < 1-e+b) (hl.mul ht) (hj.mul hm) (hg.mul hm)
  have h₂ := variable_work (show 0 < r+b by linarith) (by linarith : 0 < e+1)
    (by linarith : 0 < 1-e+1) (hl.mul hm) (hj.mul ht) (hg.mul ht)
  rw [show 1-e+1=2-e by ring] at h₂
  have hc : 1+2*b+r+e ≤ bill b e r := le_max_of_le_right (le_max_left _ _)
  have hd : 2+b+r-e ≤ bill b e r := le_max_of_le_right (le_max_right _ _)
  have h₃ := ((((hl.mul ht).mul (hj.mul hm)).upper.mul (hm.upper.right 2))).weaken
    (show _ ≤ bill b e r by linarith)
  have h₄ := ((((hl.mul hm).mul (hj.mul ht)).upper.mul (hm.upper.right 2))).weaken
    (show _ ≤ bill b e r by linarith)
  have h₅ := ((hl.mul (hg.mul (ht.mul hm))).upper.right 2).weaken
    (show _ ≤ bill b e r by linarith)
  have hw : NatUpper (fun n => halfWork n (M n) (side e n) (splitCount e n) (P n))
      (bill b e r) :=
    ((h₃.add (h₁.weaken (le_max_of_le_left (le_max_left _ _)))).add
      (h₄.add (h₂.weaken (le_max_of_le_left (le_max_right _ _))))).add h₅
  exact (hw.add hw).add ((NatUpper.const 1).weaken (by linarith))

theorem proposition_4_2 {κ : ℝ} (modes : GradedModes) (hr : PartitionLaw κ)
    (hb : 0 < b) (he : 0 < e) (he' : e < 1) (hm : Growth M b) :
    ∃ W, NatUpper W (B b e) ∧ ∀ᶠ n in atTop,
      DF (fun (x : Data (CycleVars n (M n))) (_ : Unit) => weightedCycle x) (W n) := by
  obtain ⟨L,hc,hl⟩ := asymptotic_crossing modes hr hb he (M:=M) (J:=side e) hm (side_growth he.le)
  refine ⟨_,expense hb he he' (Real.sqrt_nonneg _) hm (P:=L) hl,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact weighted_work (hc n).some (split_ge _ hn)

theorem scalar_rate {κ : ℝ} (modes : GradedModes) (hr : PartitionLaw κ)
    (ha : 0 < a) (ha' : a ≤ 1) (he : 0 < e) (he' : e < 1) :
    ∃ W, NatUpper W (B (a/2) e) ∧ ∀ᶠ n in atTop,
      DF (fun (x : Data (PVars n (side a n))) (_ : Unit) => scalar x) (W n) := by
  obtain ⟨M,hm,ht⟩ := lemma_4_3 ha ha'
  obtain ⟨W,hw,hc⟩ := proposition_4_2 modes hr (half_pos ha) he he' (M:=M) hm
  refine ⟨W,hw,?_⟩
  filter_upwards [ht,hc] with n hg hc'
  obtain ⟨F⟩ := hg
  have hh := (F.free n).thenDo hc'
  rw [zero_add] at hh
  exact hh.congr fun x _ => (F.restrict x).symm

theorem score_rate (ha : 0 < a) (ha' : a ≤ 1) (hc : 3 ≤ c) (hp : NatUpper P c) :
    NatUpper (fun n => scoresCost n (side a n) (P n)) c := by
  have hd : Growth (side a) a := side_growth ha.le
  have hn := (Growth.nat.mul hd).upper.weaken (show _ ≤ c by linarith)
  have hm := (Growth.nat.mul (Growth.nat.mul Growth.nat)).upper.weaken
    (show _ ≤ c by linarith)
  exact (((hn.add (hn.add hn)).add hm).add
    (((((hp.scale 5).add ((NatUpper.const 3).weaken (by linarith))).scale 2).add hm).scale _)).add
      (hm.right _)

theorem theorem_4_4 {κ : ℝ} (modes : GradedModes) (hr : PartitionLaw κ)
    (ha : 0 < a) (ha' : a ≤ 1) (he : 0 < e) (he' : e < 1) :
    NatUpper (fun n => size .tensor n (side a n)) (max 3 (B (a/2) e)) := by
  obtain ⟨W,hw,h⟩ := scalar_rate modes hr ha ha' he he'
  have hc := le_max_left (3:ℝ) (B (a/2) e)
  have hs := score_rate ha ha' hc (hw.weaken (le_max_right _ _))
  have hm := (Growth.nat.mul (Growth.nat.mul Growth.nat)).upper.weaken
    (show _ ≤ max 3 (B (a/2) e) by linarith)
  apply ((hs.add (hm.scale 6)).add (n_upper.weaken (by linarith))).reduce
  filter_upwards [h,eventually_gt_atTop 0] with n hn hp
  haveI : NeZero n := ⟨hp.ne'⟩
  apply (size_le (tensor_circuit (scores_from_scalar hn)).eac).trans
  apply le_of_eq
  ring

end MatrixComplexity.TensorAttention
