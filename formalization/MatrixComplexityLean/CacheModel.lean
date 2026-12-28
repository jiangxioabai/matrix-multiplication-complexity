import MatrixComplexityLean.TransformerCacheReduction
import MatrixComplexityLean.TranscendentalWork

/-! # The online update problem, Definitions 2.1–2.3 -/

noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates
open CircuitWork ArithmeticFormula Set

variable {T F I J : Type} [Fintype T] [Fintype F] {N d k L s : ℕ}

/-- Token and channel labels may use any finite coordinate systems.
The clock gives an order-preserving identification of tokens with [N]. -/
structure Clock (N : ℕ) (time : T → ℕ) : Prop where
  card : Fintype.card T = N
  inj : Function.Injective time
  bounded : ∀ t, time t < N

theorem Clock.first {time : T → ℕ} (ht : Clock N time) (hk : k ≤ N) :
    ∃ e : Fin k ↪ T, ∀ i, time (e i) = i.val := by
  let f : T → Fin N := fun i => ⟨time i,ht.bounded i⟩
  have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨fun _ _ h => ht.inj (congrArg Fin.val h),by rw [ht.card,Fintype.card_fin]⟩
  let v := Equiv.ofBijective f hf
  exact ⟨(Fin.castLEEmb hk).trans v.symm.toEmbedding,fun i =>
    congrArg Fin.val (v.apply_symm_apply (Fin.castLE hk i))⟩

abbrev Edit (k : ℕ) (F : Type) := Data (Fin k × F)

open scoped Classical in
def editMatrix (e : Fin k ↪ T) (u : Edit k F) : Matrix T F ℝ :=
  Matrix.of fun t f => if h : t ∈ range e then u (h.choose,f) else 0

@[simp] theorem edit_row (e : Fin k ↪ T) (u : Edit k F) (i : Fin k) (f : F) :
    editMatrix e u (e i) f = u (i,f) := by
  have h : e i ∈ range e := ⟨i,rfl⟩
  simp only [editMatrix,Matrix.of_apply,dif_pos h,e.injective h.choose_spec]

theorem edit_miss (e : Fin k ↪ T) (u : Edit k F) (t : T) (h : t ∉ range e) (f : F) :
    editMatrix e u t f = 0 := by simp [editMatrix,h]

theorem edit_eq (e : Fin k ↪ T) (u : Edit k F) (V : Matrix T F ℝ)
    (hit : ∀ i f, V (e i) f = u (i,f))
    (miss : ∀ t ∉ range e, ∀ f, V t f = 0) : editMatrix e u = V := by
  ext t f
  by_cases h : t ∈ range e
  · obtain ⟨i,rfl⟩ := h
    rw [edit_row,hit]
  · rw [edit_miss e u t h,miss t h]

/-- Only layers with indices less than L are read from the weight sequence. -/
def states (time : T → ℕ) (W : ℕ → CacheLayer F) (X : Matrix T F ℝ) :
    ℕ → Matrix T F ℝ
  | 0 => X
  | i+1 => (W i).hidden time (states time W X i)

def projection (w : CacheLayer F) (b : Bool) := if b then w.value else w.key

abbrev Port (L : ℕ) (T F : Type) := Fin L × Bool × T × F

/-- The full collection of all key and value cache entries. -/
def updateMap (L : ℕ) (time : T → ℕ) (e : Fin k ↪ T) (W : ℕ → CacheLayer F)
    (X : Matrix T F ℝ) (u : Edit k F) (q : Port L T F) : ℝ :=
  (states time W (X + editMatrix e u) q.1.val *
    projection (W q.1.val) q.2.1) q.2.2.1 q.2.2.2

/-- Either the work or the number of transcendental operations of a
regular exact program. Preprocessing precedes the program quantifier. -/
def Charge (trans : Bool) (f : Data I → Data J) (s : ℕ) :=
  if trans then TC univ f s else EAC univ f s

def UpdateBound (L k N d : ℕ) (arbitrary trans : Bool) (s : ℕ) : Prop :=
  ∀ {T F : Type} [Fintype T] [Fintype F] (time : T → ℕ) (e : Fin k ↪ T),
    Clock N time → Fintype.card F = d → (arbitrary = true ∨ ∀ i, time (e i) = i.val) →
    ∀ (W : ℕ → CacheLayer F) (X : Matrix T F ℝ), Charge trans (updateMap L time e W X) s

/-- Least uniform bound, equivalently the worst case of the instance
minima, for first or arbitrary known positions. -/
def updateCost (L k N d : ℕ) (arbitrary trans : Bool) :=
  sInf {s | UpdateBound L k N d arbitrary trans s}

theorem Charge.tc {f : Data I → Data J} {b : Bool} (h : Charge b f s) : TC univ f s := by
  cases b
  · obtain ⟨c,hc,_,he⟩ := (show EAC univ f s from h)
    exact ⟨s,c,hc,(transCount_arithmetic c.program).trans hc,he⟩
  · exact h

theorem charge_of_eac {f : Data I → Data J} (b : Bool) (h : EAC univ f s) : Charge b f s := by
  cases b
  · exact h
  · exact Charge.tc (b:=false) h

/-- Free specializations consist of copies of input coordinates and constants. -/
theorem aliases [Fintype I] [Fintype J] (f : Data I → Data J)
    (hf : ∀ j, (∃ i, ∀ x, f x j = x i) ∨ (∃ c, ∀ x, f x j = c)) : DF f 0 := by
  have hh (j : J) : ∃ p : Formula I, (∀ x, p.value x = f x j) ∧ p.operations = 0 := by
    rcases hf j with ⟨i,hi⟩ | ⟨c,hc⟩
    · exact ⟨.read i, fun x => (hi x).symm,rfl⟩
    · exact ⟨.scalar c, fun x => (hc x).symm,rfl⟩
  choose p h w using hh
  have H := (df_formula p).congr (f':=f) (fun x j => h j x)
  simpa only [w,Finset.sum_const_zero] using H

end MatrixComplexity.TransformerCacheUpdates
