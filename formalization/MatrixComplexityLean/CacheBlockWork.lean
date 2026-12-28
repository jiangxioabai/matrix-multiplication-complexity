import MatrixComplexityLean.CacheModel
import MatrixComplexityLean.CircuitMatrixProducts

/-! # Exact online operations on rectangular blocks -/

noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates
open CircuitWork ArithmeticFormula Set

abbrev card := Fintype.card

abbrev MatWork {X I J : Type} (A : Data X → Matrix I J ℝ) (s : ℕ) :=
  EAC univ (fun x (u : I × J) => A x u.1 u.2) s

variable {X I J K T D : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K]
  [Fintype T] [Fintype D] {w s t k : ℕ}

theorem mw_mul {A : Data X → Matrix I J ℝ} {B : Data X → Matrix J K ℝ}
    (ha : MatWork A s) (hb : MatWork B t)
    (hp : Provides (card I) (card J) (card K) w) :
    MatWork (fun x => A x * B x) (s+t+w) :=
  (ha.pair hb).thenDo ((hp.get (I:=I) (J:=J) (K:=K) le_rfl le_rfl le_rfl).asEAC univ)

theorem mw_add {A B : Data X → Matrix I J ℝ} (ha : MatWork A s) (hb : MatWork B t) :
    MatWork (fun x => A x + B x) (s+t+card I*card J) := by
  rw [← Fintype.card_prod]
  exact (ha.pair hb).thenDo ((df_op .add Sum.inl Sum.inr).asEAC univ)

theorem add_fixed {f : Data X → Data I} (hf : EAC univ f s) (c : Data I) :
    EAC univ (fun x i => c i + f x i) (s+card I) := by
  exact (hf.thenDo ((df_translate (-c)).asEAC univ)).congr (by simp [sub_eq_add_neg,add_comm])

theorem mw_div {A : Data X → Matrix I J ℝ} {b : Data X → Data I}
    (ha : MatWork A s) (hb : EAC univ b t) (hn : ∀ x i, b x i ≠ 0) :
    MatWork (fun x => Matrix.of fun i j => A x i j / b x i) (s+t+card I*card J) := by
  let U := {z : Data ((I × J) ⊕ I) | ∀ i, z (.inr i) ≠ 0}
  have h := Budget.divide (U:=U) (Sum.inl : I × J → (I × J) ⊕ I)
    (fun u => Sum.inr u.1) (fun _ hz u => hz u.1)
  rw [← Fintype.card_prod]
  exact (ha.pair hb).compOn h.eac (fun x _ => hn x)

/-- The layer-zero rule charges only the edits. The original projected
rows are available to the circuit as scalar constants. -/
theorem base_projection (X₀ : Matrix T D ℝ) (e : Fin k ↪ T) (R : Matrix D D ℝ)
    (hp : Provides k (card D) (card D) w) :
    MatWork (fun u => (X₀ + editMatrix e u) * R) (w+k*card D) := by
  classical
  let U (u : Edit k D) := Matrix.of fun i j => u (i,j)
  have hu : MatWork U 0 := read false univ id
  have hR : MatWork (fun _ : Edit k D => R) 0 :=
    (aliases (fun _ : Edit k D => fun q : D × D => R q.1 q.2) (fun q => .inr ⟨R q.1 q.2,fun _ => rfl⟩)).asEAC univ
  have hp' : Provides (card (Fin k)) (card D) (card D) w := by simpa [card] using hp
  let A := X₀ * R
  let Y (u : Edit k D) (q : Fin k × D) := A (e q.1) q.2 + (U u * R) q.1 q.2
  have hY : EAC univ Y (w+k*card D) := by
    have h := add_fixed (mw_mul hu hR hp') (fun q => A (e q.1) q.2)
    simpa only [card,Fintype.card_prod,Fintype.card_fin,zero_add] using h
  let Z (y : Data (Fin k × D)) (q : T × D) :=
    if h : q.1 ∈ range e then y (h.choose,q.2) else A q.1 q.2
  have hz : DF Z 0 := by
    apply aliases
    intro q
    by_cases h : q.1 ∈ range e
    · exact .inl ⟨(h.choose,q.2), fun _ => by simp only [Z,dif_pos h]⟩
    · exact .inr ⟨A q.1 q.2, fun _ => by simp only [Z,dif_neg h]⟩
  apply (hY.thenDo (hz.asEAC univ)).congr
  rintro u ⟨i,f⟩
  change Z (Y u) (i,f) = ((X₀ + editMatrix e u) * R) i f
  rw [Matrix.add_mul,Matrix.add_apply]
  by_cases h : i ∈ range e
  · obtain ⟨j,rfl⟩ := h
    have h : e j ∈ range e := ⟨j,rfl⟩
    simp only [Z,dif_pos h,e.injective h.choose_spec,Y,A,U,Matrix.mul_apply,edit_row,Matrix.of_apply]
  · simp only [Z,dif_neg h,A,Matrix.mul_apply,edit_miss e _ i h,zero_mul,Finset.sum_const_zero,add_zero]

def blockWeights (time : T → ℕ) (a : I → T) (b : J → T)
    (S : Matrix T T ℝ) : Matrix I J ℝ := Matrix.of fun i j => maskedWeight time S (a i) (b j)

theorem mw_weights (time : T → ℕ) (a : I → T) (b : J → T)
    {H : Data X → Matrix T D ℝ} (W : CacheLayer D)
    (hq : MatWork (fun x => H x * W.query) s) (hk : MatWork (fun x => H x * W.key) t)
    (hp : Provides (card I) (card D) (card J) w) :
    MatWork (fun x => blockWeights time a b (W.scores (H x))) (s+t+w+card I*card J) := by
  have hq' : MatWork (fun x => (H x * W.query).submatrix a id) s :=
    hq.view (fun u : I × D => (a u.1,u.2))
  have hk' : MatWork (fun x => (H x * W.key).submatrix b id |>.transpose) t :=
    hk.view (fun u : D × J => (b u.2,u.1))
  have he := (mw_mul hq' hk' hp).thenDo (Budget.exps univ (id : I × J → I × J)).eac
  let f (x : Data (I × J)) (u : I × J) := if time (b u.2) ≤ time (a u.1) then x u else 0
  have hf : DF f 0 := by
    apply aliases
    intro u
    by_cases h : time (b u.2) ≤ time (a u.1)
    · exact .inl ⟨u,fun _ => by simp [f,h]⟩
    · exact .inr ⟨0,fun _ => by simp [f,h]⟩
  rw [← Fintype.card_prod]
  exact he.thenDo (hf.asEAC univ)

/-- One partial numerator and denominator, completed with any fixed
contributions from a disjoint collection of columns. -/
def chunk (b : J → T) (M : Matrix I J ℝ) (V : Matrix T D ℝ)
    (C : Matrix I D ℝ) (c : Data I) : Matrix I D ℝ :=
  Matrix.of fun i f => (C i f + ∑ j, M i j * V (b j) f) / (c i + ∑ j, M i j)

theorem mw_chunk (b : J → T) {M : Data X → Matrix I J ℝ}
    {V : Data X → Matrix T D ℝ} (C : Matrix I D ℝ) (c : Data I)
    (hm : MatWork M (4*w)) (hv : MatWork V w)
    (hp : Provides (card I) (card J) (card D) w)
    (hij : card I * card J ≤ w) (hid : card I * card D ≤ w) (hi : card I ≤ w)
    (hn : ∀ x i, c i + ∑ j, M x i j ≠ 0) :
    MatWork (fun x => chunk b (M x) (V x) C c) (14*w) := by
  have hv' : MatWork (fun x => (V x).submatrix b id) w := hv.view (fun u : J × D => (b u.1,u.2))
  let A (x : Data X) := Matrix.of fun i f => C i f + ∑ j, M x i j * V x (b j) f
  let d (x : Data X) (i : I) := c i + ∑ j, M x i j
  have hA : MatWork A (4*w+w+w+card I*card D) := by
    rw [← Fintype.card_prod]
    exact add_fixed (mw_mul hm hv' hp) (fun q => C q.1 q.2)
  have hd : EAC univ d (4*w+card I*card J+card I) :=
    add_fixed (hm.thenDo ((df_total (fun i j => (i,j))).asEAC univ)) c
  exact (mw_div hA hd hn).mono (by omega)

end MatrixComplexity.TransformerCacheUpdates
