import MatrixComplexityLean.DeltaTableProviders

/-!
# Arbitrary chunk lengths and explicit Table 2 costs

All products and the inverse can be chosen independently, including
the last short chunk. Worst-case product costs below range over lengths
at most the selected chunk length. The dimension dependence of the
logarithms is explicit.
-/
noncomputable section
namespace MatrixComplexity.DeltaRule
open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler

def maxChunkCost (r : ℕ) (cost : ℕ → ℕ) := (Finset.range (r+1)).sup cost

theorem le_maxChunkCost {n r : ℕ} (h : n ≤ r) (cost : ℕ → ℕ) :
    cost n ≤ maxChunkCost r cost :=
  Finset.le_sup (f := cost) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

/-- Two Gram products, the shared inverse, two products with the
incoming state, two residual products, and the outgoing update. -/
def tableWork (u d m r : ℕ) : ℕ :=
  2 * maxChunkCost r (fun n => tableProductCost u n d n) + tableInverseCost r +
    (2 * maxChunkCost r (fun n => tableProductCost u n d m) +
     2 * maxChunkCost r (fun n => tableProductCost u n n m) +
     maxChunkCost r (fun n => tableProductCost u d n m))

theorem tableOps {N d m r u : ℕ} (hr : r ≤ u) (hd : d ≤ u) (hm : m ≤ u) :
    ∃ ops : ChunkSubprogramFamily N r d m, ∀ i,
      let n := Chunk.intervalLength N r i.val
      let P := ops i
      P.gram.program.arithmeticCount = tableProductCost u n d n ∧
      P.stateProduct.program.arithmeticCount = tableProductCost u n d m ∧
      P.residualProduct.program.arithmeticCount = tableProductCost u n n m ∧
      P.outgoingProduct.program.arithmeticCount = tableProductCost u d n m ∧
      n*n + P.inverse.program.arithmeticCount ≤ tableInverseCost r ∧
      P.preparationDepth ≤ 2 * tableDepth u + 1 + tableInverseDepth r ∧
      P.applicationDepth ≤ 5 * tableDepth u + 4 := by
  have hn (i : Fin (chunkCount N r)) : Chunk.intervalLength N r i.val ≤ r :=
    scheduledChunk_intervalLength_le_width N r i.val
  have hu (i) := (hn i).trans hr
  choose G hG hg using fun i => tableProduct_mem (hu i) hd (hu i)
  choose S hS hs using fun i => tableProduct_mem (hu i) hd hm
  choose Z hZ hz using fun i => tableProduct_mem (hu i) (hu i) hm
  choose O hO ho using fun i => tableProduct_mem hd (hu i) hm
  choose I hI hi using fun i => tableInverse_mem r _ (hn i)
  refine ⟨fun i => ⟨G i,I i,S i,Z i,O i⟩, fun i =>
    ⟨hg i,hs i,hz i,ho i,hi i,?_,?_⟩⟩
  · change 2 * (G i).depthBound + 1 + (I i).depthBound ≤ _
    have := hG i
    have := hI i
    omega
  · change 2 * (S i).depthBound + 2 * (Z i).depthBound + (O i).depthBound + 4 ≤ _
    have := hS i
    have := hZ i
    have := hO i
    omega

/-- Finite Theorem 4.3. This gives a concrete upper bound even when
the ambient dimensions lie outside the power-growth regime. -/
theorem arbitrary_chunk_circuit {N d m r u : ℕ} (hpos : 0 < r)
    (hr : r ≤ N) (hn : N ≤ u) (hd : d ≤ u) (hm : m ≤ u) :
    ∃ C : Code (FinDeltaCoordinate N d m) (Fin N × Fin m), C.DivisionFree ∧
      (∀ input t c, C.value input (t,c) = finDeltaReadoutAt input t c) ∧
      C.arithmeticCount ≤ chunkCount N r * tableWork u d m r +
        6 * (N*m) + chunkCount N r * (d*m) ∧
      C.program.depth ≤ (2 * tableDepth u + 1 + tableInverseDepth r) +
        chunkCount N r * (5 * tableDepth u + 4) := by
  obtain ⟨ops,hops⟩ := tableOps (N := N) (hr.trans hn) hd hm
  refine ⟨compiledCanonicalDelta hpos ops,compiledCanonicalDelta_divisionFree hpos ops,
    compiledCanonicalDelta_value hpos ops,?_,compiledCanonicalDelta_depth_le hpos ops
      (fun i => (hops i).2.2.2.2.2.1) (fun i => (hops i).2.2.2.2.2.2)⟩
  let G := maxChunkCost r (fun n => tableProductCost u n d n)
  let S := maxChunkCost r (fun n => tableProductCost u n d m)
  let Z := maxChunkCost r (fun n => tableProductCost u n n m)
  let O := maxChunkCost r (fun n => tableProductCost u d n m)
  have hpre (i) : (ops i).preparationWork ≤ 2 * G + tableInverseCost r := by
    obtain ⟨hg,_,_,_,hi,_⟩ := hops i
    have h : (ops i).gram.program.arithmeticCount ≤ G :=
      hg.trans_le (le_maxChunkCost (scheduledChunk_intervalLength_le_width N r i.val)
        (fun n => tableProductCost u n d n))
    unfold ChunkSubprograms.preparationWork
    omega
  have hpost (i) : (ops i).applicationWork ≤
      2*S + 2*Z + O + 3*(r*m) + d*m := by
    obtain ⟨_,hs,hz,ho,_⟩ := hops i
    have hlen := scheduledChunk_intervalLength_le_width N r i.val
    have hS : (ops i).stateProduct.program.arithmeticCount ≤ S := hs.trans_le (le_maxChunkCost hlen (fun n => tableProductCost u n d m))
    have hZ : (ops i).residualProduct.program.arithmeticCount ≤ Z := hz.trans_le (le_maxChunkCost hlen (fun n => tableProductCost u n n m))
    have hO : (ops i).outgoingProduct.program.arithmeticCount ≤ O := ho.trans_le (le_maxChunkCost hlen (fun n => tableProductCost u d n m))
    have h := Nat.mul_le_mul_right m hlen
    unfold ChunkSubprograms.applicationWork
    omega
  refine (compiledCanonicalDelta_arithmeticCount_le hpos ops hpre hpost).trans ?_
  calc
    _ = chunkCount N r * tableWork u d m r + 3 * (chunkCount N r * r) * m +
          chunkCount N r * (d*m) := by unfold tableWork; dsimp only [G,S,Z,O]; ring
    _ ≤ chunkCount N r * tableWork u d m r + 3 * (2*N) * m +
          chunkCount N r * (d*m) := by
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (chunkCount_mul_width_le_twice hpos hr))) _) _
    _ = _ := by ring

/-- Logarithmic product depths give the stated total depth whenever
the dimensions are polynomial in N, including d=N and m≤N. -/
theorem table_depth_bound (H : ℕ) :
    ∃ D > (0:ℝ), ∀ {N r u : ℕ}, 2 ≤ N → 0 < r → r ≤ N → u ≤ N ^ H →
      ((2 * tableDepth u + 1 + tableInverseDepth r +
        chunkCount N r * (5 * tableDepth u + 4) : ℕ) : ℝ) ≤
      D * (Real.log (N:ℝ)^2 + ((N:ℝ)/r) * Real.log (N:ℝ)) := by
  let step := RankProductProgram.stepDepth (Fin 2) (Fin 2) (Fin 2) (Fin 8)
  obtain ⟨A,hA,h⟩ := depthCoefficients_of_binary_levels (1+H*step) 70
  refine ⟨2*A,by positivity,?_⟩
  intro N r u hN hr hrN hu
  have hl : 1 ≤ Nat.clog 2 N :=
    (show 1 ≤ Nat.clog 2 2 by decide).trans (Nat.clog_mono_right 2 hN)
  have hw : Nat.clog 2 u ≤ Nat.clog 2 N * H := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    exact hu.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < (2:ℕ)) _) _)
  have hL : tableDepth u ≤ (1+H*step) * Nat.clog 2 N := by
    exact (Nat.add_le_add hl (Nat.mul_le_mul_right step hw)).trans_eq (by ring)
  have hJ : tableInverseDepth r ≤ 70 * (Nat.clog 2 N * Nat.clog 2 N) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.clog_mono_right 2 hrN) (Nat.clog_mono_right 2 hrN))
  obtain ⟨hpre,hpost⟩ := h hN hL hJ
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  refine (scheduledDepth_le_rounded N r _ _ _ hr hrN hA.le hlog le_rfl hpre hpost).trans ?_
  nlinarith [mul_nonneg hA.le (sq_nonneg (Real.log (N:ℝ)))]

/-- The schedule of Theorem 4.3 for every chunk length. H is any
fixed upper exponent for the dimensions. The bound is simultaneous
over d, m, r at each size and applies in particular to every fixed
d and m once N exceeds both. -/
theorem table_chunk_schedule (H : ℕ) (hH : 1 ≤ H) :
    ∃ D > (0:ℝ), ∀ {N d m r : ℕ}, 2 ≤ N → d ≤ N ^ H → m ≤ N ^ H → 0 < r → r ≤ N →
    ∃ C : Code (FinDeltaCoordinate N d m) (Fin N × Fin m), C.DivisionFree ∧
      (∀ input t c, C.value input (t,c) = finDeltaReadoutAt input t c) ∧
      (C.arithmeticCount:ℝ) ≤ (chunkCount N r:ℝ) * tableWork (max N (max d m)) d m r +
        6 * ((N:ℝ)*m) + 2 * ((N:ℝ)/r) * ((d:ℝ)*m) ∧
      (C.program.depth:ℝ) ≤ D * (Real.log (N:ℝ)^2 + ((N:ℝ)/r) * Real.log (N:ℝ)) := by
  obtain ⟨D,hD,hdepth⟩ := table_depth_bound H
  refine ⟨D,hD,?_⟩
  intro N d m r hN hd hm hp hr
  let u := max N (max d m)
  have hu : u ≤ N ^ H := max_le
    (by simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < N by omega) hH)
    (max_le hd hm)
  obtain ⟨C,hc,hcorrect,hw,hb⟩ := arbitrary_chunk_circuit hp hr (le_max_left _ (max d m))
    ((le_max_left d m).trans (le_max_right _ _)) ((le_max_right d m).trans (le_max_right _ _))
  refine ⟨C,hc,hcorrect,?_,(Nat.cast_le.mpr hb).trans (hdepth hN hp hr hu)⟩
  have hq : (chunkCount N r:ℝ) ≤ 2 * ((N:ℝ)/r) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (Nat.cast_pos.mpr hp)).mpr
    exact_mod_cast chunkCount_mul_width_le_twice hp hr
  refine le_trans (Nat.cast_le.mpr hw) ?_
  push_cast
  exact add_le_add_right (mul_le_mul_of_nonneg_right hq (by positivity)) _

end MatrixComplexity.DeltaRule
