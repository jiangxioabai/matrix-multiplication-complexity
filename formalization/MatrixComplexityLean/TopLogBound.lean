import MatrixComplexityLean.TopLeafCount
import MatrixComplexityLean.TopExtended

/-! # Nested faces of the nonnegative orthant force distinct leaves -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


variable {C n d : ℕ} [NeZero n] [NeZero d]

def ray (b : Fin n) (t : Data (Fin n)) : Data (Batch n n d) :=
  Sum.elim (fun p => t p.1) (fun q => if q.1 = b ∧ q.2 = 0 then (1:ℝ) else 0)

theorem ray_score (b : Fin n) (t : Data (Fin n)) (i j : Fin n) :
    similarity (ray (d := d) b t) i j = if j = b then t i else 0 := by
  by_cases h : j = b <;> simp [similarity,ray,h]

def face (b : Fin n) (k : ℕ) : Set (Data (Batch n n d)) :=
  {x | ∃ t, ray b t = x ∧ ∀ i, (i.val < k → 0 < t i) ∧ (k ≤ i.val → t i = 0)}

theorem faces_nested (b : Fin n) (k : ℕ) :
    face (d := d) b k ⊆ closure (face b (k+1)) := by
  rintro _ ⟨t,rfl,h⟩
  let v (s : ℝ) (i : Fin n) := if i.val = k then s else t i
  have hv : v 0 = t := by
    funext i
    by_cases he : i.val = k
    · simp [v,he,(h i).2 he.ge]
    · simp [v,he]
  have hc : Continuous (fun s => ray (d := d) b (v s)) := by
    apply continuous_pi
    intro i
    cases i with
    | inl p =>
      by_cases he : p.1.val = k <;> simp [ray,v,he,continuous_const,continuous_id']
    | inr q => exact continuous_const
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [hv] at ht
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine ⟨v s,rfl,fun i => ?_⟩
  by_cases he : i.val = k
  · simp [v,he,show 0 < s from hs]
  · simp only [v,if_neg he]
    exact ⟨fun _ => (h i).1 (by omega),fun _ => (h i).2 (by omega)⟩

theorem extended_lower (hn : 2 ≤ n) {c s : ℕ} {rat : Bool}
    (h : Fits rat univ (predict (r := n) (c := n) (d := d)) s c) :
    n+1 ≤ 3^c := by
  obtain ⟨T,_,ht,_,hc⟩ := h
  let b : Fin n := ⟨1,hn⟩
  apply chain_lower ht (predict_finite ..) hc n (face b)
  · exact ⟨_,0,rfl,by simp⟩
  · exact fun k _ => faces_nested b k
  rintro i j hij hj _ ⟨t,rfl,ht⟩ _ ⟨u,rfl,hu⟩ he
  let l : Fin n := ⟨i,by omega⟩
  have h1 := (ht l).2 le_rfl
  have h2 := (hu l).1 hij
  have h0 := congrFun he l
  have ha : IsFirstMax (similarity (ray (d := d) b t) l) 0 := by
    intro q
    simp [ray_score,h1]
  have hb : IsFirstMax (similarity (ray (d := d) b u) l) b := by
    intro q
    by_cases hh : q = b
    · simp [hh]
    · simp [ray_score,hh,h2.ne,h2.le]
  rw [(predict_iff ..).mpr ha,(predict_iff ..).mpr hb] at h0
  norm_num [b] at h0

theorem extended_min (hp : FastPowerSums C) (hd : FastHankel C) (hn : 2 ≤ n) (d : ℕ)
    [NeZero d] :
    let q := compareMin false univ (predict (r := n) (c := n) (d := d))
    n+1 ≤ 3^q ∧ q ≤ 2*bits n := by
  have h := (extended_upper hp hd n d).fits
  obtain ⟨a,ha⟩ := compare_attained h
  refine ⟨extended_lower hn ha,h.compare_le.trans ?_⟩
  apply Nat.clog_le_of_le_pow
  rw [two_mul,pow_add]
  have := bits_cap n
  nlinarith

end MatrixComplexity.BatchedTop1
