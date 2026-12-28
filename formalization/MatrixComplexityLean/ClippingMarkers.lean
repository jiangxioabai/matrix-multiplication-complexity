import MatrixComplexityLean.ClippingPadding
import MatrixComplexityLean.ClippingHardInstances
import MatrixComplexityLean.ClippingMarkedDependence
import MatrixComplexityLean.ClippingInputDependence
import MatrixComplexityLean.ClippingUnitDimensions

/-!
# A strictly clipped family charging the number of free coordinates

This separate restriction pays for the derivative ratios in both aspect
ratios. It avoids having to assume that a particular gradient coordinate
is nonzero at the base point of the frozen execution.
-/

noncomputable section

namespace MatrixComplexity.PerExampleGradientClipping

open CircuitWork Set Filter
open scoped Matrix Topology

variable {X I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {m T d s n : ℕ} [NeZero d]

theorem reduce_marked (h : Solves (active m T d) (first m T d) s)
    (ht : Fintype.card K + 2 ≤ T) (hi : Fintype.card I + 2 ≤ d) (hj : Fintype.card J + 2 ≤ d)
    (u : Data X → Data (Fin m))
    (A : Data X → Fin m → Matrix K I ℝ) (B : Data X → Fin m → Matrix K J ℝ)
    (hu : ∀ e, wire (fun z => u z e))
    (ha : ∀ e k l, wire (fun z => A z e k l)) (hb : ∀ e k l, wire (fun z => B z e k l)) :
    Solves univ (fun z (_ : Unit) => markedBatchScalar (u z) (fun e => (A z e)ᵀ * B z e)) s := by
  have h' := reduce_active h (Sum.inl (β := I) false) (Sum.inl (β := J) false)
    (K := Bool ⊕ K) (by simpa [Nat.add_comm] using ht)
    (by simpa [Nat.add_comm] using hi) (by simpa [Nat.add_comm] using hj)
    (fun z e => markerFeatures (A z e)) (fun z e => markerBackprop (u z e) (B z e))
  have hx (e : Fin m) (k : Bool ⊕ K) (l : Bool ⊕ I) :
      wire (fun z => markerFeatures (A z e) k l) := by
    cases k <;> cases l <;> first | exact wire_const _ | exact ha _ _ _
  have hy (e : Fin m) (k : Bool ⊕ K) (l : Bool ⊕ J) :
      wire (fun z => markerBackprop (u z e) (B z e) k l) := by
    rcases k with (a|k) <;> rcases l with (b|l)
    · cases a <;> cases b <;> simp [markerBackprop,markerBlock,Matrix.diagonal_apply]
      all_goals first | exact wire_const _ | exact hu e
    · exact wire_const _
    · exact wire_const _
    · exact hb _ _ _
  have hg (z : Data X) (e : Fin m) :
      1 < frobeniusSq ((markerFeatures (A z e))ᵀ * markerBackprop (u z e) (B z e)) := by
    rw [markerFeatures_transpose_mul,markedGradient_norm_sq]
    linarith [frobeniusSq_nonneg ((A z e)ᵀ * B z e),sq_nonneg (u z e)]
  apply (h' hx hy hg).congr
  intro z _ _
  simp only [markerFeatures_transpose_mul,markedBatchScalar_eq_clippedEntry]

def entries (z : Data (Fin m × I × J)) (e : Fin m) : Matrix I J ℝ := fun i j => z (e,i,j)

theorem essential_entries (h : Solves univ (fun (z : Data (Fin m × I × J)) (_ : Unit) =>
    markedBatchScalar (fun _ => 0) (entries z)) s) :
    m * (Fintype.card I * Fintype.card J) ≤ 2*s+1 := by
  classical
  obtain ⟨tree,ht,hv⟩ := h
  obtain ⟨x,r,l,P,out,_,hr,_,_,_,he,_,hp⟩ :=
    tree.exists_frozen _ isOpen_univ univ_nonempty hv
  have hcard := clippingRequiredInputs_card_le P (out ())
    (fun z => markedBatchScalar (fun _ => 0) (entries z)) (Metric.ball x r) Finset.univ
    (fun z hz => congrFun (he z hz) ())
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at hcard
  refine le_trans (hcard ?_) (by omega)
  rintro ⟨e,i,j⟩ _
  let a := (e,i,j)
  let E : Data (Fin m × I × J) := Pi.single a 1
  let D := Matrix.single i j (1:ℝ)
  have hD : D ≠ 0 := fun h => by simpa [D] using congrArg (fun M => M i j) h
  have ha (t : ℝ) :
      entries (x+t • E) = Function.update (entries x) e (entries x e + t • D) := by
    funext b
    ext u v
    by_cases h : b = e
    · subst b
      simp [entries,E,a,D,Pi.single_apply,Matrix.single_apply,Prod.ext_iff,eq_comm]
    · simp [entries,E,a,h,Pi.single_apply,Function.update_of_ne h]
  have hc : Continuous (fun t : ℝ => x + t • E) := by fun_prop
  have hball := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := x) hr)
  have hall : ∀ᶠ t : ℝ in 𝓝[>] 0, x+t • E ∈ Metric.ball x r ∧ x+(-t) • E ∈ Metric.ball x r := by
    have hall' : ∀ᶠ t : ℝ in 𝓝 0, x+t • E ∈ Metric.ball x r :=
      hc.continuousAt (x := 0) (by simpa using hball)
    have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
    exact (hall'.and (hneg.eventually hall')).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht',ht₁,ht₂⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and hall).exists
  have stable (t : ℝ) (b : Fin m × I × J) (h : b ≠ (e,i,j)) :
      (x+t • E) b = x b := by simp [E,a,Pi.single_eq_of_ne h]
  rcases markedBatchScalar_opposite_perturbations (fun _ => 0) (entries x) e D ht'.ne' hD with h|h
  · exact ⟨_,ht₁,x,Metric.mem_ball_self hr,stable t,by rwa [ha]⟩
  · exact ⟨_,ht₂,x,Metric.mem_ball_self hr,stable (-t),by rwa [ha,neg_smul,← sub_eq_add_neg]⟩

theorem charge_ratios (h : Solves (active m T d) (first m T d) s) (hm : 1 ≤ m)
    (hn : 1 ≤ n) (ht : n+2 ≤ T) (hd : 2*n+2 ≤ d) :
    1 ≤ s ∧ m*(n*n) ≤ 2*s := by
  let I := Fin n
  let J := Fin (2*n)
  have hh := reduce_marked h (I := I) (J := J) (K := I)
    (by simpa [I] using ht) (by simp [I]; omega) (by simpa [J] using hd)
    (fun _ _ => 0) (fun _ _ => 1) entries
    (fun _ => wire_const _) (fun _ _ _ => wire_const _) (fun _ _ _ => wire_read _)
  simp only [Matrix.transpose_one,Matrix.one_mul] at hh
  have hk := essential_entries hh
  simp only [I,J,Fintype.card_fin] at hk
  rw [show m*(n*(2*n)) = 2*(m*(n*n)) by ring] at hk
  have : 0 < m*(n*n) := by positivity
  omega

/-- A single token already makes every other feature essential on a
strictly clipped family. -/
theorem single_token_bound (h : Solves (active m T d) (first m T d) s)
    (ht : 1 ≤ T) : m*(d-1) ≤ 2*s+1 := by
  let F := Fin (d-1)
  let X := Fin m × Unit × F
  let x (z : Data X) (p : Fin m × F) := z (p.1,(),p.2)
  have hd : 0 < d := NeZero.pos _
  have h' := reduce_active h (Sum.inl (β := F) ()) (Sum.inl (β := F) ())
    (K := Unit) (by simpa using ht) (by simp [F]; omega) (by simp [F]; omega)
    (fun z => singleTokenFeatures (x z)) (fun _ _ => singleTokenBackprop)
    (by rintro e t (_|i); exact wire_const _; exact wire_read _)
    (by intro e t i; exact wire_const _) (by
      intro z e
      have hn : frobeniusSq ((singleTokenFeatures (x z) e)ᵀ * singleTokenBackprop (F := F)) =
          4 + ∑ f, (x z (e, f)) ^ 2 := by
        simp [frobeniusSq,singleTokenFeatures,singleTokenBackprop,Matrix.mul_apply,
          Fintype.sum_sum_type] <;> ring
      rw [hn]
      have : (0:ℝ) ≤ ∑ f, (x z (e,f))^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      linarith)
  have hw := essential_entries (m := m) (I := Unit) (J := F)
    (h'.congr (fun z _ _ => singleToken_clippedEntry (x z)))
  simpa [F] using hw

end MatrixComplexity.PerExampleGradientClipping
