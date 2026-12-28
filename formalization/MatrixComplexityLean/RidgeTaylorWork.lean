import MatrixComplexityLean.RidgeTaylor
import MatrixComplexityLean.RidgeVectors

/-! # Computing all coefficients together by small matrix-vector operations -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

open Matrix AnalyticTaylor PowerSeries

namespace Taylor

variable {n d s k : ℕ}


abbrev level (n d s : ℕ) := Stage (univ : Set (Data (PredictionIn n d))) s

def stepCost (n d : ℕ) := n*(d*2)+n+d*(n*2)+d*(n*2)+d+d*(d*2)+n*(d*2)+n+d*2+d*2+1

structure Saved (x : Data (PredictionIn n d)) (k : ℕ) (A : level n d s) : Prop where
  raw : A.Vec id
  wgt : A.Vec (W x k)
  res : A.Vec (R x k)
  prev : ∀ j ≤ k, A.Free (F x j)

variable {x : Data (PredictionIn n d)} {A : level n d s}

theorem Saved.zero (x : Data (PredictionIn n d)) :
    Saved x 0 (Stage.start univ) := by
  have h (z) : path x z 0 = x := by funext i; simp [path]
  refine ⟨fun i => Or.inl ⟨i,fun _ => rfl⟩,?_,?_,?_⟩
  · intro i
    exact Or.inr ⟨weights (train x) i,fun z => by simp [W,tc,w,h]⟩
  · intro i
    exact Or.inr ⟨(rhs (train x) - left (train x) *ᵥ weights (train x)) i,
      fun z => by simp [R,tc,r,w,h]⟩
  · intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact Or.inr ⟨prediction x (),fun z => by simp [F,tc,h]⟩

theorem Saved.next (h : Saved x k A) :
    ∃ Z : level n d (s+stepCost n d), Saved x (k+1) Z := by
  have hy : A.Vec (Y (n:=n) (d:=d) k) := by
    intro i
    by_cases he : k = 0
    · simp only [Y,if_pos he]; exact h.raw (.inl (.inr i))
    · simp only [Y,if_neg he]; exact Stage.Free.const _
  obtain ⟨B,hb,b⟩ := A.mulVec (fun z => left (train z)) _ (fun i j => h.raw (.inl (.inl (i,j)))) h.wgt
  obtain ⟨C,hc,c⟩ := (hy.next hb).op b .sub
  have cu : C.Vec (U x k) := c
  have ac : Stage.Carries A C := hb.trans hc
  obtain ⟨D,hd',v⟩ := C.mulVec (fun _ => (left (train x))ᵀ) _ (fun _ _ => Stage.Free.const _) cu
  have ad : Stage.Carries A D := ac.trans hd'
  obtain ⟨E,he,e⟩ := D.mulVec (fun z => (left (train z))ᵀ) _
    (fun i j => (h.raw (.inl (.inl (j,i)))).next ad) (h.res.next ad)
  obtain ⟨G,hg,g⟩ := (v.next he).op e .add
  obtain ⟨H,hh,bw⟩ := G.mulVec (fun _ => (gram (left (train x)))⁻¹) _
    (fun _ _ => Stage.Free.const _) g
  have hw : H.Vec (W x (k+1)) := by
    intro i; simp_rw [w_step]; exact bw i
  obtain ⟨P,hp,hm⟩ := H.mulVec (fun _ => left (train x)) _ (fun _ _ => Stage.Free.const _) hw
  have cp : Stage.Carries C P := hd'.trans (he.trans (hg.trans (hh.trans hp)))
  obtain ⟨Q,hq,hr⟩ := (cu.next cp).op hm .sub
  have qr : Q.Vec (R x (k+1)) := by
    intro i; simp_rw [r_step]; exact hr i
  have aq : Stage.Carries A Q := ac.trans (cp.trans hq)
  obtain ⟨S,hs,u₁⟩ := Stage.dot (v:=fun _ => ask x) (fun _ => Stage.Free.const _)
    (hw.next (hp.trans hq))
  have as' : Stage.Carries A S := aq.trans hs
  obtain ⟨T,ht,u₂⟩ := Stage.dot (v:=ask) (fun i => (h.raw (.inr i)).next as') (h.wgt.next as')
  obtain ⟨Z,hz,hf⟩ := Stage.plus (u₁.next ht) u₂
  have qz : Stage.Carries Q Z := hs.trans (ht.trans hz)
  have az : Stage.Carries A Z := aq.trans qz
  have hn : Saved x (k+1) Z := by
    refine ⟨h.raw.next az,hw.next (hp.trans (hq.trans qz)),qr.next qz,?_⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl|hl
    · rw [show F x (k+1) = _ from funext fun z => f_step x z k]; exact hf
    · exact (h.prev j (Nat.le_of_lt_succ hl)).next az
  have eq : s+n*(d*2)+Fintype.card (Fin n)+d*(n*2)+d*(n*2)+Fintype.card (Fin d)+
      d*(d*2)+n*(d*2)+Fintype.card (Fin n)+d*2+d*2+1 = s+stepCost n d := by
    simp only [stepCost,Fintype.card_fin,Nat.add_assoc]
  rw [← eq]
  exact ⟨Z,hn⟩

theorem construct (x : Data (PredictionIn n d)) (j : ℕ) :
    ∃ Z : level n d (j*stepCost n d), Saved x j Z := by
  induction j with
  | zero => rw [zero_mul]; exact ⟨_,Saved.zero x⟩
  | succ j ih =>
    obtain ⟨Z,h⟩ := ih
    rw [Nat.succ_mul]
    exact h.next

theorem joint (hnd : d ≤ n) (hd : 0 < d) (x : Data (PredictionIn n d)) (j : ℕ) :
    AC univ (fun (z : Data (PredictionIn n d)) (i : Fin (j+1)) =>
      coeff i.val (series 0 (fun t => prediction (path x z t) ()))) (20*(j+1)*n*d) := by
  obtain ⟨Z,h⟩ := construct x j
  apply (Z.finish (fun z (i : Fin (j+1)) => F x i.val z)
    (fun i => h.prev _ (Nat.le_of_lt_succ i.isLt))).mono _ le_rfl
  have hc : stepCost n d ≤ 20*n*d := by
    have h₁ := Nat.mul_le_mul_left n hd
    have h₂ := Nat.mul_le_mul_right d hnd
    unfold stepCost
    nlinarith
  exact (Nat.mul_le_mul (Nat.le_succ j) hc).trans_eq (by rw [Nat.succ_eq_add_one]; ring)

end Taylor

end MatrixComplexity.RidgePrediction
