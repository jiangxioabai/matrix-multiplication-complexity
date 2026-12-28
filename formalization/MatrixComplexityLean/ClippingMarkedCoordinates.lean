import MatrixComplexityLean.ClippingMarkers
import MatrixComplexityLean.ClippingBatchRatio
import MatrixComplexityLean.ClippingRatioProgram

/-! # The two marked matrix families in free coordinates -/

noncomputable section

namespace MatrixComplexity.PerExampleGradientClipping.Marked

open CircuitWork Set
open scoped Matrix

abbrev Block (m n L : ℕ) := Fin m × Fin n × Fin L
abbrev Free (m n L : ℕ) :=
  (Block m n L ⊕ Block m L n) ⊕ (Block m n n ⊕ Fin m)
abbrev Mat (n L : ℕ) := Matrix (Fin n) (Fin L) ℝ
abbrev BlockMap (n L : ℕ) (I : Type) := Mat n L → Mat L n → Matrix I (Fin n) ℝ

variable {m n L T d s : ℕ} [NeZero d] {I : Type} [Fintype I]

def A (z : Data (Free m n L)) (e : Fin m) : Mat n L :=
  fun i j => z (.inl (.inl (e,i,j)))
def B (z : Data (Free m n L)) (e : Fin m) : Mat L n :=
  fun i j => z (.inl (.inr (e,i,j)))
def Z (z : Data (Free m n L)) (e : Fin m) : Mat n n :=
  fun i j => z (.inr (.inl (e,i,j)))
def u (z : Data (Free m n L)) (e : Fin m) : ℝ := z (.inr (.inr e))

def H (F W : BlockMap n L I) (z : Data (Free m n L)) (e : Fin m) :=
  F (A z e) (B z e) + W (A z e) (B z e) * Z z e

def target (F W : BlockMap n L I) (z : Data (Free m n L)) (_ : Unit) :=
  markedBatchScalar (u z) (H F W z)

def recovered (F W : BlockMap n L I) (z : Data (Free m n L)) (p : Block m n n) :=
  ((W (A z p.1) (B z p.1))ᵀ * H F W z p.1) p.2.1 p.2.2

theorem tall (h : Solves (active m T d) (first m T d) s) (ht : L+n+2 ≤ T) (hd : n+2 ≤ d) :
    Solves univ (target (m := m) (n := n) (L := L) (fun a b => a*b) (fun _ _ => 1)) s := by
  have hh := reduce_marked h (K := Fin L ⊕ Fin n) (I := Fin n) (J := Fin n)
    (by simpa using ht) (by simpa using hd) (by simpa using hd)
    (u (m := m) (n := n) (L := L))
    (fun z e => (Matrix.fromCols (A z e) 1)ᵀ) (fun z e => Matrix.fromRows (B z e) (Z z e))
    (fun _ => wire_read _)
    (by rintro e (k|k) i; exact wire_read _; exact wire_const _)
    (by rintro e (k|k) i <;> exact wire_read _)
  apply hh.congr
  intro z _ _
  unfold target H
  simp only [Matrix.transpose_transpose,Matrix.fromCols_mul_fromRows,Matrix.one_mul]

theorem wide (h : Solves (active m T d) (first m T d) s) (ht : 2*n+2 ≤ T) (hd : L+2 ≤ d)
    (hn : n+2 ≤ d) :
    Solves univ (target (m := m) (n := n) (L := L) (fun a _ => aᵀ) (fun _ b => b)) s := by
  have hh := reduce_marked h (K := Fin n ⊕ Fin n) (I := Fin L) (J := Fin n)
    (by simpa [two_mul] using ht) (by simpa using hd) (by simpa using hn)
    (u (m := m) (n := n) (L := L))
    (fun z e => Matrix.fromRows (A z e) (B z e)ᵀ) (fun z e => Matrix.fromRows 1 (Z z e))
    (fun _ => wire_read _)
    (by rintro e (k|k) i <;> exact wire_read _)
    (by rintro e (k|k) i; exact wire_const _; exact wire_read _)
  apply hh.congr
  intro z _ _
  unfold target H
  simp only [Matrix.transpose_fromRows,Matrix.transpose_transpose,Matrix.fromCols_mul_fromRows,
    Matrix.mul_one]

def shift (z : Data (Free m n L)) (p : Free m n L) (t : ℝ) : Data (Free m n L) :=
  fun y => z y + t * (if y=p then 1 else 0)
def aux (e : Fin m) : Free m n L := .inr (.inr e)
def coord (p : Block m n n) : Free m n L := .inr (.inl p)

theorem shift_aux (F W : BlockMap n L I) (z : Data (Free m n L)) (e : Fin m) (t : ℝ) :
    target F W (shift z (aux e) t) () =
      markedBatchScalar (Function.update (u z) e (u z e + t)) (H F W z) := by
  have hu : u (shift z (aux e) t) = Function.update (u z) e (u z e + t) := by
    funext b
    by_cases hb : b = e
    · subst b; simp [u,shift,aux]
    · simp [u,shift,aux,hb,Function.update_of_ne hb]
  rw [target,hu]
  unfold H A B Z; simp [shift,aux]

theorem shift_coord (F W : BlockMap n L I) (z : Data (Free m n L))
    (e : Fin m) (i j : Fin n) (t : ℝ) :
    target F W (shift z (coord (e,i,j)) t) () =
      markedBatchScalar (u z) (Function.update (H F W z) e
        (H F W z e + t • (W (A z e) (B z e) * Matrix.single i j (1:ℝ)))) := by
  let z' := shift z (coord (e,i,j)) t
  have ha : A z' = A z := by unfold A; simp [z',shift,coord]; rfl
  have hb : B z' = B z := by unfold B; simp [z',shift,coord]; rfl
  have hu : u z' = u z := by unfold u; simp [z',shift,coord]
  have he : H F W z' = Function.update (H F W z) e
      (H F W z e + t • (W (A z e) (B z e) * Matrix.single i j (1:ℝ))) := by
    funext b
    by_cases h : b=e
    · subst b
      have hz : Z z' e = Z z e + t • Matrix.single i j (1:ℝ) := by
        ext a b
        simp [z',Z,shift,coord,Matrix.single_apply,Prod.ext_iff,eq_comm]
      rw [Function.update_self,H,H,ha,hb,hz,Matrix.mul_add,Matrix.mul_smul,add_assoc]
    · have hz : Z z' b = Z z b := by unfold Z; simp [z',shift,coord,h]; rfl
      rw [Function.update_of_ne h,H,H,ha,hb,hz]
  unfold target
  rw [hu,he]

end MatrixComplexity.PerExampleGradientClipping.Marked
