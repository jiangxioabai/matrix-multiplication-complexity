import MatrixComplexityLean.HigherInputs
import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-! # Rational graded operators and the finite unequal crossing identity -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


def partitions (h : ℕ) := Fintype.card (Nat.Partition h)

theorem partitions_mono : Monotone partitions := by
  apply monotone_nat_of_le_succ
  intro h
  let f : Nat.Partition h → Nat.Partition (h+1) := fun p =>
    ⟨1 ::ₘ p.parts, by
      intro i hi
      rcases Multiset.mem_cons.mp hi with rfl | h'
      · exact one_pos
      · exact p.parts_pos h', by simp [p.parts_sum, add_comm]⟩
  apply Fintype.card_le_of_injective f
  intro p q hp
  apply Nat.Partition.ext
  have he : 1 ::ₘ p.parts = 1 ::ₘ q.parts := congrArg Nat.Partition.parts hp
  simpa using he

def weightDim (w : ℤ) := if w < 0 then 0 else partitions w.toNat

theorem weight_le {w : ℤ} {k : ℕ} (h : w ≤ k) : weightDim w ≤ partitions k := by
  unfold weightDim
  split
  · exact Nat.zero_le _
  · apply partitions_mono
    omega

/-- Block entries indexed by output and input weight and two basis numbers. -/
abbrev Mode := ℤ → ℤ → ℕ → ℕ → ℚ

def block (E : ℕ) (w : ℤ) (p q : Mode) (l j : ℕ) : ℚ :=
  ∑ x ∈ Finset.range (weightDim w), p E w l x * q w E x j

def freq (E H z : ℕ) : ℤ := (z:ℤ) - (E+H:ℕ)

def upWeight (E H z t : ℕ) : ℤ := E + (H:ℤ) - freq E H z - t
def downWeight (E H z t : ℕ) : ℤ := E + freq E H z - H + t

def qentry (E H z : ℕ) (p : ℕ → Mode) (q : Mode) (l j : ℕ) : ℚ :=
  ∑ t : Fin (2*H+1), (-1:ℚ)^t.val * block E (upWeight E H z t) (p t) q l j

/-- Graded mode identity with normalized dual basis. The factor 1/H! is absorbed
in the second family. The two equations are block entries of (27) and (28)–(29).
The weights E acted upon by the same operators range over all natural numbers. -/
def GradedModes : Prop :=
  ∀ H : ℕ,
    ∃ (p : Fin (partitions H) → ℕ → Mode) (q : Fin (partitions H) → Mode),
    ∀ (E : ℕ) (i k : Fin (partitions H)) (l j : Fin (partitions E)),
    (∀ z : ℕ, qentry E H z (p i) (q k) l j =
      ∑ t : Fin (2*H+1), (-1:ℚ)^t.val *
        block E (downWeight E H z t) (q k) (p i t) l j) ∧
    (∑ z : Fin (2*(E+H)+1), qentry E H z (p i) (q k) l j) =
      if i=k ∧ j=l then 1 else 0

structure Crossing (n m L : ℕ) where
  A : Fin L → Fin n → Fin m → ℚ
  B : Fin L → Fin n → Fin m → ℚ
  C : Fin L → Fin n → Fin m → ℚ
  D : Fin L → Fin n → Fin m → ℚ
  spec : ∀ i k j l, (∑ u, (A u i j * B u k l + C u i l * D u k j)) =
    if i=k ∧ j=l then 1 else 0

def modeCount (E H : ℕ) := (2*(E+H)+1)*((2*H+1)*partitions (E+H))

theorem block_pad {E k : ℕ} {w : ℤ} (hw : w ≤ k) (p q : Mode) (l j : ℕ) (c : ℚ) :
    (∑ x : Fin (partitions k), (if x.val < weightDim w then c * q w E x j else 0) *
      p E w l x) = c * block E w p q l j := by
  unfold block
  rw [Finset.mul_sum]
  suffices (∑ x : Fin (partitions k), (if x.val < weightDim w then
        c * (p E w l x * q w E x j) else 0)) =
      ∑ x ∈ Finset.range (weightDim w), c * (p E w l x * q w E x j) by
    rw [← this]
    apply Finset.sum_congr rfl
    intro x _
    split <;> ring
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun x _ => x.val)
  · simp
  · intros x _ y _ h
    exact Fin.ext h
  · intro y hy
    have hy' := Finset.mem_range.mp hy
    exact ⟨⟨y,hy'.trans_le (weight_le hw)⟩,by simpa using hy',rfl⟩
  · intros; rfl

/-- Insert the intermediate basis in the exchanged order at nonpositive modes
and in the original order at positive modes. -/
theorem lemma_4_1 (modes : GradedModes) {E H : ℕ}
    (hn : n ≤ partitions H) (hm : m ≤ partitions E) :
    Nonempty (Crossing n m (modeCount E H)) := by
  obtain ⟨p,q,eqn⟩ := modes H
  let I := Fin (2*(E+H)+1) × Fin (2*H+1) × Fin (partitions (E+H))
  let e : I ≃ Fin (modeCount E H) := Fintype.equivFinOfCardEq (by simp [I,modeCount])
  let f := Fin.castLE hn
  let g := Fin.castLE hm
  let A (u : I) (i : Fin n) (j : Fin m) :=
    let w := downWeight E H u.1 u.2.1
    if freq E H u.1 ≤ 0 then
      if u.2.2.val < weightDim w then
        (-1:ℚ)^u.2.1.val * p (f i) u.2.1 w E u.2.2 (g j)
      else 0
    else 0
  let B (u : I) (k : Fin n) (l : Fin m) :=
    q (f k) E (downWeight E H u.1 u.2.1) (g l) u.2.2
  let C (u : I) (i : Fin n) (l : Fin m) :=
    p (f i) u.2.1 E (upWeight E H u.1 u.2.1) (g l) u.2.2
  let D (u : I) (k : Fin n) (j : Fin m) :=
    let w := upWeight E H u.1 u.2.1
    if freq E H u.1 ≤ 0 then 0 else
      if u.2.2.val < weightDim w then (-1:ℚ)^u.2.1.val * q (f k) w E u.2.2 (g j) else 0
  refine ⟨A ∘ e.symm,B ∘ e.symm,C ∘ e.symm,D ∘ e.symm,?_⟩
  intro i k j l
  obtain ⟨h1,h2⟩ := eqn E (f i) (f k) (g l) (g j)
  have hf : f i = f k ↔ i = k := (Fin.castLE_injective hn).eq_iff
  have hg : g j = g l ↔ j = l := (Fin.castLE_injective hm).eq_iff
  simp only [hf,hg] at h2
  rw [← h2, ← Equiv.sum_comp e]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, I, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : freq E H z ≤ 0
  · rw [h1]
    apply Finset.sum_congr rfl
    intro t _
    simp only [A,B,C,D,hz,if_true,mul_zero,add_zero]
    apply block_pad
    unfold downWeight
    omega
  · unfold qentry
    apply Finset.sum_congr rfl
    intro t _
    simp only [A,B,C,D,hz,if_false,zero_mul,zero_add]
    simp_rw [mul_comm (p (f i) t.val E (upWeight E H z t) (g l) _)]
    apply block_pad
    unfold upWeight
    omega

end MatrixComplexity.TensorAttention
