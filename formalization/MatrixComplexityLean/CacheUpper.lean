import MatrixComplexityLean.CacheProjectedStep
import MatrixComplexityLean.WeightedProductWork

/-!
# Finite work of all update circuits

The recursion requests right projections from the preceding level. In
particular, no multiplication of an N by d variable table by a fresh
d by d matrix is charged at the upper levels, even when d exceeds N.
-/

noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates
open CircuitWork Set

variable {T D : Type} [Fintype T] [Fintype D] {N d k L s w : ℕ} {arb tc : Bool}

def blockCost (u v d : ℕ) := rectWork u d v + rectWork u v d + u*v + u*d + u

theorem blockCost_spec (u v d : ℕ) : BlockBound u v d (blockCost u v d) := by
  unfold blockCost
  exact ⟨(rectWork_spec _ _ _).mono (by omega),(rectWork_spec _ _ _).mono (by omega),
    by omega,by omega,by omega⟩

def baseCost (k d : ℕ) := rectWork k d d + k*d

def levelCost (L k N d : ℕ) :=
  baseCost k d + if L ≤ 1 then 0 else if L = 2 then blockCost k N d + blockCost N k d
    else blockCost N N d

def depthFactor (L : ℕ) := L * (32^L + 32^L)

theorem level_projections (time : T → ℕ) (e : Fin k ↪ T)
    (W : ℕ → CacheLayer D) (X : Matrix T D ℝ) (i : ℕ) (hi : i < L) :
    Projections (fun u => states time W (X + editMatrix e u) i)
      (32^i * levelCost L k (card T) (card D)) := by
  let B := levelCost L k (card T) (card D)
  have hb : Projections (fun u => X + editMatrix e u) B := by
    intro R
    exact (base_projection X e R (rectWork_spec _ _ _)).mono (by
      unfold B levelCost baseCost; omega)
  induction i with
  | zero => simpa only [states,pow_zero,one_mul] using hb
  | succ i ih =>
    have hL : ¬ L ≤ 1 := by omega
    by_cases he : L = 2
    · have h₁ : BlockBound k (card T) (card D) B :=
        (blockCost_spec _ _ _).mono (by simp only [B,levelCost,if_neg hL,if_pos he]; omega)
      have h₂ : BlockBound (card T) k (card D) B :=
        (blockCost_spec _ _ _).mono (by simp only [B,levelCost,if_neg hL,if_pos he]; omega)
      have h := split_projection time (W 0) X e hb h₁ h₂
      obtain rfl : i = 0 := by omega
      simpa only [states,Nat.zero_add,pow_one] using h
    · have hw : B ≤ 32^i * B := Nat.le_mul_of_pos_left _ (by positivity)
      have h₃ : BlockBound (card T) (card T) (card D) (32^i*B) :=
        (blockCost_spec _ _ _).mono (le_trans (by
          simp only [B,levelCost,hL,he,if_false]; omega) hw)
      have h := all_rows time (W i) (ih (by omega)) h₃
      apply h.mono
      rw [pow_succ',Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)

theorem all_cache_work (time : T → ℕ) (e : Fin k ↪ T)
    (W : ℕ → CacheLayer D) (X : Matrix T D ℝ) (L : ℕ) :
    EAC univ (updateMap L time e W X) (depthFactor L * levelCost L k (card T) (card D)) := by
  let B := levelCost L k (card T) (card D)
  let f := fun i : Fin L => fun u q => updateMap L time e W X u (i,q)
  have h (i : Fin L) : EAC univ (f i) (32^L * B + 32^L * B) := by
    have h₀ := (level_projections time e W X i i.isLt).mono
      (Nat.mul_le_mul_right B (Nat.pow_le_pow_right (show 0 < 32 by decide) i.isLt.le))
    have h₁ := (h₀ (W i).key).pair (h₀ (W i).value)
    apply (h₁.view (fun q : Bool × T × D => if q.1 then .inr q.2 else .inl q.2)).congr
    rintro u ⟨b,j⟩
    cases b <;> rfl
  have hb (i : Fin L) : Budget univ (f i) (32^L * B + 32^L * B) (32^L * B + 32^L * B) := by
    obtain ⟨c,hc,_,he⟩ := h i
    exact ⟨c,hc,(transCount_arithmetic _).trans hc,he⟩
  rw [depthFactor, Nat.mul_assoc,Nat.add_mul]
  exact (Budget.parallel f hb).eac

theorem finite_upper (L k N d : ℕ) (arb tc : Bool) :
    UpdateBound L k N d arb tc (depthFactor L * levelCost L k N d) := by
  intro T D _ _ time e ht hd _ W X
  apply charge_of_eac
  simpa only [card,ht.card,hd] using all_cache_work time e W X L

theorem update_mem (L k N d : ℕ) (arb tc : Bool) :
    UpdateBound L k N d arb tc (updateCost L k N d arb tc) :=
  csInf_mem (s:={s | UpdateBound L k N d arb tc s}) ⟨_,finite_upper L k N d arb tc⟩

theorem update_upper (L k N d : ℕ) (arb tc : Bool) :
    updateCost L k N d arb tc ≤ depthFactor L * levelCost L k N d :=
  csInf_le (s:={s | UpdateBound L k N d arb tc s}) (OrderBot.bddBelow _) (finite_upper L k N d arb tc)

end MatrixComplexity.TransformerCacheUpdates
