import MatrixComplexityLean.CacheBlockWork

/-! # Propagating requested projections by causal blocks (Appendix B) -/

noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates
open CircuitWork Set
open scoped Classical

variable {X I J T D : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype T] [Fintype D]
  {w s t k : ℕ}

def Projections (H : Data X → Matrix T D ℝ) (w : ℕ) :=
  ∀ R : Matrix D D ℝ, MatWork (fun x => H x * R) w

theorem Projections.mono {H : Data X → Matrix T D ℝ} (h : Projections H w) (hw : w ≤ s) :
    Projections H s := fun R => (h R).mono hw

def nextV (W : CacheLayer D) (R : Matrix D D ℝ) := W.value * W.output * R

theorem step_formula (time : T → ℕ) (W : CacheLayer D) (H : Matrix T D ℝ)
    (R : Matrix D D ℝ) (i : T) (f : D) :
    (W.hidden time H * R) i f = (H * R) i f +
      (∑ j, maskedWeight time (W.scores H) i j * (H * nextV W R) j f) /
        (∑ j, maskedWeight time (W.scores H) i j) := by
  simp only [CacheLayer.hidden, Matrix.add_mul,Matrix.add_apply,nextV,Matrix.mul_assoc]
  congr 1
  rw [Matrix.mul_apply]
  simp only [causalWeightMatrix,Matrix.of_apply,div_mul_eq_mul_div,Finset.sum_div]

structure BlockBound (u v d w : ℕ) : Prop where
  scores : Provides u d v w
  values : Provides u v d w
  uv : u*v ≤ w
  ud : u*d ≤ w
  rows : u ≤ w

theorem BlockBound.mono {u v d : ℕ} (h : BlockBound u v d w) (hw : w ≤ s) :
    BlockBound u v d s :=
  ⟨h.scores.mono hw,h.values.mono hw,h.uv.trans hw,h.ud.trans hw,h.rows.trans hw⟩

theorem block_projection (time : T → ℕ) (W : CacheLayer D) (a : I → T) (b : J → T)
    {H : Data X → Matrix T D ℝ} (h : Projections H w) (R : Matrix D D ℝ)
    (C : Matrix I D ℝ) (c : Data I) (hb : BlockBound (card I) (card J) (card D) w)
    (hn : ∀ x i, c i + ∑ j, maskedWeight time (W.scores (H x)) (a i) (b j) ≠ 0) :
    MatWork (fun x => (H x * R).submatrix a id +
      chunk b (blockWeights time a b (W.scores (H x))) (H x * nextV W R) C c) (16*w) := by
  have hy : MatWork (fun x => (H x * R).submatrix a id) w :=
    (h R).view (fun u : I × D => (a u.1,u.2))
  have hm := mw_weights time a b (H:=H) W (h W.query) (h W.key) hb.scores
  have hM := hm.mono (show w+w+w+card I*card J ≤ 4*w by have := hb.uv; omega)
  have hv := mw_chunk b C c (M:=fun x => blockWeights time a b (W.scores (H x)))
    (V:=fun x => H x * nextV W R) hM (h _) hb.values hb.uv hb.ud hb.rows hn
  exact (mw_add hy hv).mono (by have := hb.ud; omega)

theorem all_keys (time : T → ℕ) (W : CacheLayer D) (a : I → T)
    {H : Data X → Matrix T D ℝ} (h : Projections H w) (R : Matrix D D ℝ)
    (hb : BlockBound (card I) (card T) (card D) w) :
    MatWork (fun x => (W.hidden time (H x) * R).submatrix a id) (16*w) := by
  apply (block_projection time W a id h R 0 0 hb (fun x i => by
    simpa using (causalWeightMatrix_denominator_pos time (W.scores (H x)) (a i)).ne')).congr
  rintro x ⟨i,f⟩
  simp only [Matrix.submatrix_apply,Matrix.add_apply,chunk,Matrix.of_apply,blockWeights,
    Matrix.zero_apply,Pi.zero_apply,zero_add,id_eq,step_formula]

theorem all_rows (time : T → ℕ) (W : CacheLayer D) {H : Data X → Matrix T D ℝ}
    (h : Projections H w) (hb : BlockBound (card T) (card T) (card D) w) :
    Projections (fun x => W.hidden time (H x)) (16*w) :=
  fun R => all_keys time W id h R hb

def oldRows (e : Fin k ↪ T) := (Finset.univ.map e)ᶜ

theorem oldRows_spec (e : Fin k ↪ T) (i : T) : i ∈ oldRows e ↔ i ∉ range e := by
  simp [oldRows]

theorem split_rows (e : Fin k ↪ T) (f g : T → ℝ)
    (he : ∀ i ∉ range e, f i = g i) :
    (∑ i ∈ oldRows e, f i) + (∑ j, g (e j)) = ∑ i, g i := by
  rw [Finset.sum_congr (s₂:=oldRows e) rfl
    (show ∀ i ∈ oldRows e, f i = g i from fun i hi => he i ((oldRows_spec e i).mp hi))]
  rw [← Finset.sum_map (e:=e) (f:=g),oldRows,Finset.sum_compl_add_sum]

theorem old_row_fixed (X₀ : Matrix T D ℝ) (e : Fin k ↪ T) (u : Edit k D)
    (R : Matrix D D ℝ) (i : T) (hi : i ∉ range e) (f : D) :
    ((X₀ + editMatrix e u) * R) i f = (X₀ * R) i f := by
  simp [Matrix.mul_apply,edit_miss e u i hi]

theorem old_weight_fixed (time : T → ℕ) (W : CacheLayer D)
    (X₀ : Matrix T D ℝ) (e : Fin k ↪ T) (u : Edit k D)
    (i : T) (hi : i ∉ range e) (j : T) (hj : j ∉ range e) :
    maskedWeight time (W.scores (X₀ + editMatrix e u)) i j =
      maskedWeight time (W.scores X₀) i j := by
  have he : W.scores (X₀ + editMatrix e u) i j = W.scores X₀ i j := by
    unfold CacheLayer.scores
    conv_lhs => rw [Matrix.mul_apply]
    conv_rhs => rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply,old_row_fixed X₀ e u _ i hi,old_row_fixed X₀ e u _ j hj]
  simp only [maskedWeight,he]

/-- Compute edited queries against every key, and all unedited queries
against just the edited keys, restoring their fixed contributions. -/
theorem split_projection (time : T → ℕ) (W : CacheLayer D) (X₀ : Matrix T D ℝ)
    (e : Fin k ↪ T) (h : Projections (fun u => X₀ + editMatrix e u) w)
    (he : BlockBound k (card T) (card D) w) (ho : BlockBound (card T) k (card D) w) :
    Projections (fun u => W.hidden time (X₀ + editMatrix e u)) (32*w) := by
  intro R
  let H (u) := X₀ + editMatrix e u
  let M (u) := maskedWeight time (W.scores (H u))
  let M₀ := maskedWeight time (W.scores X₀)
  let V (u) := H u * nextV W R
  let C := Matrix.of fun i f => ∑ j ∈ oldRows e, M₀ i j * (X₀ * nextV W R) j f
  let c (i) := if i ∈ range e then (1:ℝ) else ∑ j ∈ oldRows e, M₀ i j
  have hden (u i) (hi : i ∉ range e) :
      c i + ∑ j, M u i (e j) = ∑ j, M u i j := by
    rw [show c i = _ from if_neg hi]
    exact split_rows e (M₀ i) (M u i) (fun j hj => (old_weight_fixed time W X₀ e u i hi j hj).symm)
  have hnum (u i f) (hi : i ∉ range e) :
      C i f + ∑ j, M u i (e j) * V u (e j) f = ∑ j, M u i j * V u j f := by
    apply split_rows e (fun j => M₀ i j * (X₀ * nextV W R) j f) (fun j => M u i j * V u j f)
    intro j hj
    simp only [M,M₀,V,H,old_weight_fixed time W X₀ e u i hi j hj,old_row_fixed X₀ e u _ j hj]
  have hn (u i) : c i + ∑ j, M u i (e j) ≠ 0 := by
    by_cases hi : i ∈ range e
    · have hm : 0 ≤ ∑ j, M u i (e j) :=
        Finset.sum_nonneg fun _ _ => by unfold M maskedWeight; split <;> positivity
      simp only [c,if_pos hi]
      exact (add_pos_of_pos_of_nonneg one_pos hm).ne'
    · rw [hden u i hi]
      exact (causalWeightMatrix_denominator_pos time (W.scores (H u)) i).ne'
  have hh := all_keys time W e h R (by simpa [card] using he)
  have hu := block_projection time W id e h R C c (by simpa [card] using ho) hn
  have hs := (hh.pair hu).view (fun q : T × D =>
    if hi : q.1 ∈ range e then Sum.inl (hi.choose,q.2) else Sum.inr q)
  refine (hs.mono (show 16*w+16*w ≤ 32*w by omega)).congr ?_
  rintro u ⟨i,f⟩
  by_cases hi : i ∈ range e
  · simp only [dif_pos hi,Sum.elim_inl,Matrix.submatrix_apply,hi.choose_spec,id_eq]
  · simp only [dif_neg hi,Sum.elim_inr,Matrix.add_apply,Matrix.submatrix_apply,id_eq,
      chunk,Matrix.of_apply,blockWeights]
    change (H u * R) i f + (C i f + ∑ j, M u i (e j) * V u (e j) f) /
      (c i + ∑ j, M u i (e j)) = (W.hidden time (H u) * R) i f
    rw [hden u i hi,hnum u i f hi,step_formula]

end MatrixComplexity.TransformerCacheUpdates
