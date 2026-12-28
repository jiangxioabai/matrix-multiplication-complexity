import MatrixComplexityLean.TopTubeLower
import MatrixComplexityLean.TopStability

/-! # Paired challenger margins survive perturbation on a full tube -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]

variable {g m n b r c d l : ℕ} {rev : Bool} {F V B : Type} [Fintype F] [Fintype V] [Fintype B]

variable {R : Type} [Fintype R]

def early (w : Batch r c d → Wire (Triple I J L)) (speed : Data (Batch r c d))
    (u : Data (I ⊕ J)) (z : Data L) (t : ℝ) :=
  Wire.encode w u z + t • speed

theorem margins (T : Tensor I J L) {P : Data (Batch r c d) → Data Y}
    (hp : Target P l rev)
    (w : Batch r c d → Wire (Triple I J L)) (s : Data (Batch r c d))
    (e : R → Fin r) (a : R → Fin c) (h : L → R) (b : L → Bool → Fin c)
    (H : Finset (Fin c)) (hh : H.card = l) (ha : ∀ i, a i ∉ H) (hb : ∀ k y, b k y ∉ H)
    (high : ∀ i, ∀ j ∈ H, similarity (Wire.encode w 0 0) (e i) (a i) <
      similarity (Wire.encode w 0 0) (e i) j)
    (low : ∀ i, ∀ j ∉ H, j ≠ a i → (¬∃ k y, h k = i ∧ b k y = j) →
      similarity (Wire.encode w 0 0) (e i) j < similarity (Wire.encode w 0 0) (e i) (a i))
    (own : ∀ u z t k y,
      similarity (early w s u z t) (e (h k)) (b k y) -
      similarity (early w s u z t) (e (h k)) (a (h k)) =
        (if y then joinedValue T u k - z k else z k - joinedValue T u k) - 2*t) :
    ∃ p, TubeTest T P (flipWires rev w) (flipBatch rev s) p := by
  classical
  obtain ⟨p,hp'⟩ := trigger hp e a H hh ha
  let X := Batch r c d
  let Q := Data (I ⊕ J) × Data L × ℝ × Data X
  let f (q : Q) := early w s q.1 q.2.1 q.2.2.1
  let g (q : Q) := shifted w s q.1 q.2.2.1 (flipBatch rev q.2.2.2) q.2.1
  let u₀ : Q := (0,0,0,0)
  have cf : Continuous f := ((Wire.encode_continuous w).comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).add
      (((continuous_fst.comp continuous_snd).comp continuous_snd).smul continuous_const)
  have eg (q : Q) : g q = f q + (q.2.2.1*q.2.2.1) • flipBatch rev q.2.2.2 := by
    simp [g,f,shifted,early,offset,add_assoc]
  have cg : Continuous g := by
    simp_rw [show g = fun q => f q + (q.2.2.1*q.2.2.1) • flipBatch rev q.2.2.2 from funext eg]
    have hh : Continuous (fun q : Q => flipBatch rev q.2.2.2) :=
      (flip_cont rev).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    fun_prop
  have g0 : g u₀ = Wire.encode w 0 0 := by simp [g,u₀,shifted,offset]
  have near (i j k) (h : similarity (Wire.encode w 0 0) i j < similarity (Wire.encode w 0 0) i k) :
      ∀ᶠ q in 𝓝 u₀, similarity (g q) i j < similarity (g q) i k :=
    (isOpen_lt ((similarity_continuous i j).comp cg)
      ((similarity_continuous i k).comp cg)).mem_nhds (by
        simp only [Set.mem_setOf_eq,Function.comp_apply,g0]; exact h)
  have hhi : ∀ᶠ q in 𝓝 u₀, ∀ i, ∀ j ∈ H, similarity (g q) (e i) (a i) <
      similarity (g q) (e i) j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hj : j ∈ H
    · exact (near _ _ _ (high i j hj)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hj h).elim
  have hlo : ∀ᶠ q in 𝓝 u₀, ∀ i, ∀ j ∉ H, j ≠ a i → (¬∃ k y, h k = i ∧ b k y = j) →
      similarity (g q) (e i) j < similarity (g q) (e i) (a i) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hj : j ∉ H ∧ j ≠ a i ∧ (¬∃ k y, h k = i ∧ b k y = j)
    · exact (near _ _ _ (low i j hj.1 hj.2.1 hj.2.2)).mono fun _ h _ _ _ => h
    · exact Eventually.of_forall fun _ h h' h'' => (hj ⟨h,h',h''⟩).elim
  let err (q : Q) (i j) := q.2.2.1 * cross (f q) (flipBatch rev q.2.2.2) q.2.2.1 i j
  have he : ∀ᶠ q in 𝓝 u₀, ∀ i j, |err q i j| < 1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hc : Continuous (fun q : Q => |err q i j|) := by
      have hh : Continuous (fun q : Q => flipBatch rev q.2.2.2) :=
        (flip_cont rev).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
      unfold err cross
      fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (show |err u₀ i j| < 1 by simp [err,u₀]))
  obtain ⟨U,E,hu,hn,hE,hne,hnear⟩ := tube_neighborhood T (hhi.and (hlo.and he))
  refine ⟨p,U,E,hu,hn,hE,hne,?_⟩
  filter_upwards [hnear,self_mem_nhdsWithin] with t ht ht'
  have ht0 : 0 < t := ht'
  intro u hU v hV
  have eq (z) : shifted (flipWires rev w) (flipBatch rev s) u t v z =
      flipBatch rev (g (u,z,t,v)) := by
    simp [g,shifted,flip_offset,flip_invol,flip_encode]
  have hm (z : Data L) (hz : dist z (joinedValue T u) ≤ 8*t) (k : L) (y : Bool) :
      let x := g (u,z,t,v)
      let δ := similarity x (e (h k)) (b k y) - similarity x (e (h k)) (a (h k))
      let r := if y then joinedValue T u k - z k else z k - joinedValue T u k
      r - 4*t < δ ∧ δ < r := by
    have hbound (i j) : -t < t * err (u,z,t,v) i j ∧ t * err (u,z,t,v) i j < t := by
      obtain ⟨h1,h2⟩ := abs_lt.mp ((ht u hU v hV z hz).2.2 i j)
      constructor <;> nlinarith
    let i := e (h k)
    have hp (j) : similarity (g (u,z,t,v)) i j = similarity (early w s u z t) i j +
        t * err (u,z,t,v) i j := by rw [eg,perturb_score]
    have h1 := hp (b k y)
    have h2 := hp (a (h k))
    have h3 := hbound i (b k y)
    have h4 := hbound i (a (h k))
    dsimp only [i] at h1 h2 h3 h4
    dsimp only
    constructor <;> linarith only [h1,h2,h3.1,h3.2,h4.1,h4.2,own u z t k y]
  dsimp only
  constructor
  · rw [eq]
    obtain ⟨h₁,h₂,_⟩ := ht u hU v hV (joinedValue T u) (by rw [dist_self]; positivity)
    apply (hp' _ h₁).1
    intro i j hj hne
    by_cases hj' : ∃ k y, h k = i ∧ b k y = j
    · obtain ⟨k,y,rfl,rfl⟩ := hj'
      have hh := (hm (joinedValue T u) (by rw [dist_self]; positivity) k y).2
      simp only [sub_self,ite_self,sub_neg] at hh
      exact hh
    · exact h₂ _ _ hj hne hj'
  · intro z hz hlarge
    rw [eq]
    apply (hp' _ (ht u hU v hV z hz).1).2
    have hn : ¬∀ k, dist (z k) (joinedValue T u k) ≤ 4*t :=
      fun h => hlarge.not_ge ((dist_pi_le_iff (by positivity)).mpr h)
    obtain ⟨k,hk⟩ := not_forall.mp hn
    rw [Real.dist_eq,abs_le,not_and_or] at hk
    rcases hk with hk|hk
    · refine ⟨h k,b k true,hb _ _,?_⟩
      have hh := (hm z hz k true).1
      simp only [ite_true] at hh; linarith
    · refine ⟨h k,b k false,hb _ _,?_⟩
      have hh := (hm z hz k false).1
      simp only [Bool.false_eq_true,ite_false] at hh; linarith

end MatrixComplexity.BatchedTop1
