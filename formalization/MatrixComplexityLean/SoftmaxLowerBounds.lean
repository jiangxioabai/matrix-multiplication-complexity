import MatrixComplexityLean.SoftmaxRAM

/-!
# Lower bounds for sampling and greedy decoding

The sampling reduction goes straight from the factor-two gap to
one-sided certificates. This avoids a separate approximate-Max-IP
oracle and keeps the use of Chen's lemma explicit. The greedy proof
does not use the gap theorem.
-/

noncomputable section
namespace MatrixComplexity.SoftmaxSampling.OV

open Filter RationalSampling

variable {M : RAM} {P : Index} {α τ σ ε : ℝ}

/-- Theorem 5.1. Setting α = 0 includes every block of size m ≥ 2.
For a positive α the proof uses only the eventual promised subclass. -/
theorem greedy_lower_bound (hc : rOVC M) (hi : M.indexed P)
    (ha : α < 1) (hs : 0 < σ) (hs' : σ ≤ 1) (he : 0 < ε)
    (hp : OnGreedyFamily P α σ) : ¬ Fast P.bill (1-ε) := by
  intro hfast
  let θ := σ/4
  have ht : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨d,hclock,e,he',hfast'⟩ := choose_clock P.bill (by norm_num : (0:ℝ) < 1)
    le_rfl he ht hfast
  obtain ⟨h,hh,s,hcost⟩ := greedy_saving _ he' hfast'
  obtain ⟨c,hc1,hard⟩ := hc (s/2) (half_pos hcost.1)
  obtain ⟨r,hr⟩ := amplification ht (by dsimp [θ]; linarith)
  refine hard ⟨greedyProgram c P h d r, .greedy P hi h hh d r, ?_, ?_⟩
  · have tv : Tendsto (fun N => 4 * blockSize N h) atTop atTop :=
      tendsto_atTop_mono (fun N => by omega) (blocks_grow hh)
    filter_upwards [eventually_gt_atTop 0, eventually_blocks_fit hh ⌈c⌉₊,
      eventually_cap ha hh, tv.eventually hclock] with N hN hb hcap htime
    intro X Y
    have hd : Fintype.card (Fin (sourceDim c N)) + 4 ≤ dimension (4 * blockSize N h) := by
      rw [Fintype.card_fin]
      exact (Nat.add_le_add_right (source_fits c hc1 N hN) 4).trans
        (hb.2.trans (greedy_dimension N h))
    have H := greedy_pass hp hN X Y d hb.1 hcap hd (by dsimp [θ]; linarith) htime
    simp only [greedyProgram, dif_pos hN]
    exact hr _ _ _ H.1 H.2
  · refine total_time hcost r (fun _ => 1) (fun _ => 0) 0 (by norm_num : (0:ℝ)<1) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    simp only [Nat.cast_one, one_mul, pow_zero, mul_one]
    exact ⟨Real.one_le_rpow (by exact_mod_cast hN) (half_pos hcost.1).le, by positivity⟩

theorem greedy_far_lower_bound {f : Bool} (hc : rOVC M) (hi : M.indexed P)
    (ha : α < 1) (hs : 0 < σ) (hs' : σ ≤ 1) (he : 0 < ε)
    (hp : OnPromise P α f) (hP : GreedyCorrect P.law α σ) : ¬ Fast P.bill (1-ε) :=
  greedy_lower_bound hc hi ha hs hs' he (family_of_far hp hP)

/-- Theorem 4.4. Both the dimension multiplier and the implicit constant
of the external transducer are chosen after the saving is fixed. -/
theorem sample_lower_bound {f : Bool} (hc : rOVC M) (chen : Chen33 M) (hi : M.indexed P)
    (ha : 0 < α) (ha' : α < 1) (htau : 0 ≤ τ) (htau' : τ < 1) (he : 0 < ε)
    (hp : OnPromise P α f) (hP : SampleCorrect P.law α τ) : ¬ Fast P.bill (1-α-ε) := by
  intro hfast
  let θ := (1-τ)/4
  have ht : 0 < θ := by dsimp [θ]; linarith
  obtain ⟨d,hclock,e,he',hfast'⟩ := choose_clock P.bill (sub_pos.mpr ha')
    (by linarith) he ht hfast
  obtain ⟨h,b,u,hh,hbu,hβ,s,hcost⟩ := tagged_saving _ ha ha' he' hfast'
  obtain ⟨c,hc1,hard⟩ := hc (s/2) (half_pos hcost.1)
  obtain ⟨G,hG,C,k,A,hA,hgap⟩ := chen c (s/2) hc1 (half_pos hcost.1)
    (by linarith [hcost.2.1])
  obtain ⟨r,hr⟩ := amplification ht (by dsimp [θ]; linarith)
  refine hard ⟨sampleProgram G P h b u d r, .sampled G hG P hi h b u hh hbu d r, ?_, ?_⟩
  · have tv : Tendsto (fun N => taggedSize N h b u) atTop atTop := by
      apply tendsto_atTop_mono _ (blocks_grow hh)
      intro N
      have hm : 0 < replication N h b u := by unfold replication; positivity
      exact le_trans (by omega : blockSize N h ≤ 2 * blockSize N h) (Nat.le_mul_of_pos_right _ hm)
    filter_upwards [eventually_gt_atTop 0, eventually_blocks_fit hh (8*C), hgap,
      eventually_tail ht hh, tv.eventually hclock] with N hN hb hG' htail htime
    intro X Y
    let F := G.output N X Y
    have hg : ((2 * width N : ℕ):ℤ) ≤ 8 * (F.high - F.low) := by
      have hstep : (width N : ℤ) ≤ 4 * (F.high - F.low) := hG'.2.2.2 X Y
      omega
    have hd : 8 * Fintype.card (Fin (G.dim N)) + 2 ≤ dimension (taggedSize N h b u) := by
      rw [Fintype.card_fin]
      apply le_trans _ (hb.2.trans (tagged_dimension N h b u))
      rw [mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_left 8 hG'.2.1) (by decide)
    have hrep : 0 < replication N h b u := by unfold replication; positivity
    have H := sample_pass hp hP ha.le hN F d (blockSize_pos N h) hrep
      (tagged_size_bounds N h b u hbu hβ).1 hd _ hg htail (by dsimp [θ]; linarith) htime
    simp only [sampleProgram, dif_pos hN]
    exact hr _ _ _ H.1 H.2
  · refine total_time hcost r G.count G.work k hA ?_
    filter_upwards [hgap] with N hn
    exact ⟨hn.1,hn.2.2.1⟩

end MatrixComplexity.SoftmaxSampling.OV
