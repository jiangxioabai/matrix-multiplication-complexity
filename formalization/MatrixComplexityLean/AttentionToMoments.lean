import MatrixComplexityLean.PolynomialQueryGradient
import MatrixComplexityLean.PolarizationByInterpolation

/-!
# Extracting all moments from a local attention circuit

The ordered slots of length k occupy at most H batches. After the reverse pass,
assign one query to each slot, then apply polarization to the resulting slopes.
This accounts for the endpoint d^(r-1) = O(N) without any spare dimensions.
-/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention.Multipoint

open CircuitWork ArithmeticFormula PolynomialKernelFeatures Set

variable {N d r s k H : ℕ}

abbrev KV (N d : ℕ) := Rows N d ⊕ Fin N

def sample (u : Data (Fin k)) (z : Data (KV N d)) (p : Tuples d (k+1)) :=
  ∑ j, ((k+1:ℕ):ℝ) * (∑ t, u t * z (.inl (j,p t.succ)))^k * z (.inl (j,p 0)) * z (.inr j)

theorem batches (h : DF (slopeRow (N := N) (d := d) k) s) (hb : d^k ≤ H*N)
    (u : Data (Fin k)) : DF (sample (N := N) (d := d) u) (H*s) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Tuples d k) (β := Fin H × Fin N)
    (by simpa [Tuples] using hb)
  let row (p : Tuples d k) (b : Fin d) := ∑ t, if p t = b then u t else 0
  let Q (a : Fin H) (i : Fin N) := Function.extend e row (fun _ _ => 0) (a,i)
  have hq (p : Tuples d k) : Q (e p).1 (e p).2 = row p := e.injective.extend_apply _ _ _
  let P (a : Fin H) : Inputs N d → Formula (KV N d) :=
    Sum.elim (Sum.elim (fun p => .scalar (Q a p.1 p.2)) (fun p => .read (.inl p)))
      (fun j => .read (.inr j))
  let Z (a : Fin H) (z : Data (KV N d)) := fun i => (P a i).value z
  have hw (a : Fin H) : DF (fun z => slopeRow k (Z a z)) s := by
    have hc := (free_wires (P a) (by rintro ((p|p)|j) <;> rfl)).thenDo h
    rw [zero_add] at hc
    exact hc
  have he (p : Tuples d k) (z : Data (KV N d)) (j : Fin N) :
      score (Z (e p).1 z) (e p).2 j = ∑ t, u t * z (.inl (j,p t)) := by
    simp only [score,Z,P,qPort,kPort,Sum.elim_inl,Sum.elim_inr,Formula.value,hq,row,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul]
  let tail (p : Tuples d (k+1)) : Tuples d k := fun t => p t.succ
  have hu := df_parallel (fun a z => slopeRow k (Z a z)) hw
  apply (hu.view (fun p : Tuples d (k+1) => ((e (tail p)).1,(e (tail p)).2,p 0))).congr
  intro z p
  simp only [slopeRow,he]
  rfl

def ordered (k : ℕ) (z : Data (KV N d)) (p : Tuples d k) :=
  ∑ j, (∏ t, z (.inl (j,p t))) * z (.inr j)

theorem combine {m : ℕ} (w : Data (Fin m)) (u : Fin m → Data (Fin k))
    (hu : ∀ x : Fin k → ℝ, (∏ i, x i) = ∑ t, w t * (∑ i, u t i * x i)^k)
    (z : Data (KV N d)) (p : Tuples d (k+1)) :
    (∑ t, (w t / ((k+1:ℕ):ℝ)) * sample (u t) z p) = ordered (k+1) z p := by
  simp only [sample,Finset.mul_sum,ordered]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.prod_univ_succ,hu,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  have h : ((k+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

theorem per_degree (k : ℕ) (hr : Even r) (hr' : 1 ≤ r) (hk : k ≤ r) (H : ℕ) :
    ∃ b : ℕ, ∀ {N d s : ℕ} {U : Set (Data (Inputs N d))}, 2 ≤ N → 1 ≤ d → d^(r-1) ≤ H*N →
      IsOpen U → U.Nonempty → EAC U (attention N d r) s →
      DF (ordered (N := N) (d := d) k) (b*s) := by
  cases k with
  | zero =>
    refine ⟨2,?_⟩
    intro N d s U hN _ _ ho hu hc
    obtain ⟨x,hx⟩ := hu
    have hf := attention_fanin hN hr hr' (ho.mem_nhds hx) hc
    have h := df_total (fun (_ : Tuples d 0) (j : Fin N) => (Sum.inr j : KV N d))
    simp only [Tuples,Fintype.card_fun,Fintype.card_fin,pow_zero,one_mul] at h
    apply (h.mono (show N ≤ 2*s by omega)).congr
    intro z p
    simp [ordered]
  | succ k =>
    obtain ⟨m,w,u,he⟩ := polarize k
    refine ⟨m*(H*queryFactor r)+H*(m*2),?_⟩
    intro N d s U hN hd hb ho hu hc
    have hg := all_query_gradients hN hr hr' ho hu hc hk
    have hb' := (Nat.pow_le_pow_right hd (show k ≤ r-1 by omega)).trans hb
    have h := df_parallel (fun i => sample (N := N) (d := d) (u i))
      (fun i => batches hg hb' (u i))
    let f (p : Tuples d (k+1)) := Formula.total fun i : Fin m =>
      Formula.binary .mul (.scalar (w i / ((k+1:ℕ):ℝ))) (.read (i,p))
    have h' := df_formula_bound f (s := m*2)
      (f := fun x p => ∑ i, (w i / ((k+1:ℕ):ℝ)) * x (i,p))
      (fun x p => by simp [f,Formula.value,Operation.value]) (by
        intro p
        simpa only [Fintype.card_fin] using
          Formula.total_bound (fun i : Fin m => Formula.binary .mul
            (.scalar (w i / ((k+1:ℕ):ℝ))) (.read (i,p))) (s := 1) (fun _ => le_rfl))
    apply ((h.thenDo h').congr (combine w u he)).mono
    obtain ⟨x,hx⟩ := hu
    have hf := attention_fanin hN hr hr' (ho.mem_nhds hx) hc
    have hn : N*d ≤ s := by omega
    have hm : Fintype.card (Tuples d (k+1)) ≤ H*s := by
      simp only [Tuples,Fintype.card_fun,Fintype.card_fin,pow_succ]
      exact (Nat.mul_le_mul_right d hb').trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hn)
    exact (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right (m*2) hm)).trans_eq (by ring)

theorem df_sigma {I : Type} [Fintype I] {n : ℕ} {J : Fin n → Type}
    [∀ i, Fintype (J i)] (F : (i : Fin n) → Data I → Data (J i))
    (hF : ∀ i, DF (F i) s) :
    DF (fun x (p : Sigma J) => F p.1 x p.2) (n*s) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact (read true univ (fun p : Sigma J => Fin.elim0 p.1)).congr (fun _ p => Fin.elim0 p.1)
  | succ n ih =>
    have ht := ih (J := fun i => J i.succ) (fun i => F i.succ) (fun i => hF i.succ)
    let port (i : Fin (n+1)) : J i → J 0 ⊕ (Σ j : Fin n, J j.succ) :=
      Fin.cases (motive := fun i => J i → J 0 ⊕ (Σ j : Fin n, J j.succ))
        Sum.inl (fun j y => Sum.inr ⟨j,y⟩) i
    rw [Nat.succ_mul,Nat.add_comm (n*s) s]
    apply (((hF 0).pair ht).view (fun p : Sigma J => port p.1 p.2)).congr
    rintro x ⟨i,j⟩
    revert j
    refine Fin.cases ?_ (fun a => ?_) i <;> intro j <;> rfl

/-- The local half of Theorem C.1. The constant may depend on the degree
and the batch bound, never on N, d, the circuit or the open set. -/
theorem local_moments (hr : Even r) (hr' : 1 ≤ r) (H : ℕ) :
    ∃ b : ℕ, ∀ {N d s : ℕ} {U : Set (Data (Inputs N d))}, 2 ≤ N → 1 ≤ d → d^(r-1) ≤ H*N →
      IsOpen U → U.Nonempty → EAC U (attention N d r) s → T N d r ≤ b*s := by
  choose c hc using fun i : Fin (r+1) => per_degree i.val hr hr' (Nat.le_of_lt_succ i.isLt) H
  let b := Finset.univ.sup c
  refine ⟨(r+1)*b,?_⟩
  intro N d s U hN hd hb ho hu ha
  have hf (i : Fin (r+1)) : DF (ordered (N := N) (d := d) i.val) (b*s) :=
    (hc i hN hd hb ho hu ha).mono (Nat.mul_le_mul_right _ (Finset.le_sup (Finset.mem_univ i)))
  have h := df_sigma (J := fun i : Fin (r+1) => Tuples d i.val)
    (fun i => ordered (N := N) (d := d) i.val) hf
  choose p hp using (mon_onto (d := d) (r := r))
  rw [Nat.mul_assoc]
  apply minimumDF_le
  apply (h.view p).congr
  intro z m
  conv_rhs => rw [← hp m]
  rfl

end MatrixComplexity.ExactPolynomialAttention.Multipoint
