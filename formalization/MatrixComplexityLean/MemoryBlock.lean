import MatrixComplexityLean.MemoryModel
import MatrixComplexityLean.WeightedProductWork

/-! # Computing any prescribed number of weights inside a square block -/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention

open CircuitWork ArithmeticInputCode MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler
open Set

variable {n d q : ℕ}

open ArithmeticFormula

variable {u v k M : ℕ}

def deficit (N M : ℕ) := N*(N-1) - M
def blockSize (k : ℕ) := Nat.sqrt k + 1

theorem cover_block (h : k ≤ (n+1)*n) :
    ∃ (u v : ℕ) (a : Fin u → Row n) (b : Fin v → Fin n) (e : Fin k → Fin u × Fin v)
      (c : Fin ((n+1)*n-k) → Output n),
    u = blockSize k ∧ v ≤ u ∧ v ≤ n ∧ ∀ o : Output n,
      (∃ i, (a (e i).1,b (e i).2) = o) ∨ (∃ j, c j = o) := by
  classical
  let u := blockSize k
  have hu : u ≤ n+1 := Nat.sqrt_lt.mpr (h.trans_lt (by nlinarith))
  let v := min u n
  have hk : k ≤ u*v := by
    rcases le_total u n with he|he
    · rw [show v = u from min_eq_left he]
      exact (Nat.lt_succ_sqrt k).le
    · rw [show v = n from min_eq_right he]
      rcases he.eq_or_lt with he'|he'
      · rw [he']
        exact (Nat.lt_succ_sqrt k).le
      · simpa only [show u = n+1 by omega] using h
  let a := Fin.castLEEmb hu
  let b := Fin.castLEEmb (min_le_right u n)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := Fin u × Fin v)
    (by simpa using hk)
  let p : Fin k ↪ Output n :=
    ⟨fun i => (a (e i).1,b (e i).2),fun _ _ he =>
      e.injective (Prod.ext (a.injective (congrArg Prod.fst he)) (b.injective (congrArg Prod.snd he)))⟩
  have hc : Fintype.card (↥(range p)ᶜ) = (n+1)*n-k := by
    rw [Fintype.card_compl_set,Fintype.card_range p]
    simp [Output,Row]
  let f := Fintype.equivFinOfCardEq hc
  refine ⟨u,v,a,b,e,fun j => (f.symm j).val,rfl,min_le_left _ _,min_le_right _ _,?_⟩
  intro o
  by_cases ho : o ∈ range p
  · exact Or.inl ho
  · let y : ↥(range p)ᶜ := ⟨o,ho⟩
    exact Or.inr ⟨f y,congrArg Subtype.val (f.symm_apply_apply y)⟩

def stored (d : ℕ) (c : Fin q → Output n) (x : Data (Raw n d)) (j : Fin q) :=
  weight x (c j).1 (c j).2.succ

theorem stored_cost (d : ℕ) (c : Fin q → Output n) :
    ∃ s, Budget univ (stored d c) s q := by
  have h (i j : Fin q → Row n) := df_dot
    (fun (u : Fin q) (k : Fin d) => (Sum.inl (i u,k) : Raw n d))
    (fun u (k : Fin d) => Sum.inr (k,j u))
  have hh := ((h (fun u => (c u).1) (fun u => (c u).2.succ)).pair
    (h (fun u => (c u).1) (fun _ => 0))).thenDo
      (df_op .sub (fun j : Fin q => (Sum.inl j : Fin q ⊕ Fin q)) Sum.inr)
  have hb := (Budget.of_df hh univ).thenDo (Budget.exps univ id)
  rw [zero_add,Fintype.card_fin] at hb
  exact ⟨_,hb⟩

theorem block_cost (a : Fin u → Row n) (b : Fin v → Fin n) (e : Fin k → Fin u × Fin v)
    (hv : v ≤ u) :
    Budget univ (fun (x : Data (Slots n d q)) (i : Fin k) =>
      weight (raw (fun r => x (.inl r))) (a (e i).1) (b (e i).2).succ)
      (d*v + rectWork u d u + k) k := by
  let w (r : Fin d × Fin v) : Slots n d q := .inl (.inl (.inr (r.1,(b r.2).succ)))
  let z (r : Fin d × Fin v) : Slots n d q := .inl (.inl (.inr (r.1,0)))
  have ht := (df_op .sub w z).keepInputs
  have hh := (rectWork_spec u d u).call (I := Fin u) (J := Fin d) (K := Fin v)
    (by simp) (by simp) (by simpa using hv) ht
    (fun i j => .inl (.inl (.inl (.inl (a i,j)))))
    (fun j l => .inr (j,l))
  have hb := (Budget.of_df hh univ).thenDo (Budget.exps univ e)
  simp only [Fintype.card_prod,Fintype.card_fin,zero_add] at hb
  apply hb.congr
  intro x i
  unfold weight delta score raw
  congr 1
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => mul_sub _ _ _)

abbrev Grid (n : ℕ) := Row n × Row n
abbrev original (x : Data (Slots n d q)) : Data (Arg n d) := fun r => x (.inl r)
abbrev weights (x : Data (Slots n d q)) (o : Grid n) :=
  weight (raw (original x)) o.1 o.2

theorem assemble (d : ℕ) (a : Fin u → Row n) (b : Fin v → Fin n)
    (e : Fin k → Fin u × Fin v) (c : Fin q → Output n)
    (hv : v ≤ u) (hc : ∀ o : Output n,
      (∃ i, (a (e i).1,b (e i).2) = o) ∨ (∃ j, c j = o)) :
    Budget (range (actual (stored d c))) weights (d*v + rectWork u d u + k) k := by
  let W := Slots n d q ⊕ Fin k
  let port (x : Data (Slots n d q)) : Data W :=
    Sum.elim x (fun i => weight (raw (original x)) (a (e i).1) (b (e i).2).succ)
  have hh (o : Grid n) : ∃ F : Formula W, F.operations = 0 ∧
      ∀ z : Data (Arg n d), F.value (port (actual (stored d c) z)) =
        weights (actual (stored d c) z) o := by
    rcases o with ⟨i,j⟩
    refine Fin.cases (motive := fun j => ∃ F : Formula W, F.operations = 0 ∧
      ∀ z, F.value (port (actual (stored d c) z)) = weights (actual (stored d c) z) (i,j)) ?_ ?_ j
    · exact ⟨.scalar 1,rfl,fun _ => (weight_ref _ _).symm⟩
    intro l
    rcases hc (i,l) with ⟨t,ht⟩|⟨t,ht⟩
    · refine ⟨.read (.inr t),rfl,fun z => ?_⟩
      rcases Prod.mk.inj ht with ⟨rfl,rfl⟩
      rfl
    · refine ⟨.read (.inl (.inr t)),rfl,fun z => ?_⟩
      change weight (raw z) (c t).1 (c t).2.succ = weight (raw z) i l.succ
      rw [ht]
  choose F hf he using hh
  have h0 : DF (fun x j => (F j).value x) 0 := by
    simpa only [hf,Finset.sum_const_zero] using df_formula F
  have hb := ((block_cost (d := d) (q := q) a b e hv).keepInputs.thenDF h0).restrict
    (subset_univ (range (actual (stored d c))))
  rw [add_zero] at hb
  apply hb.congrOn
  rintro _ ⟨z,rfl⟩ j
  exact he j z

theorem normalize {U : Set (Data (Slots n d q))} {s t : ℕ}
    (h : Budget U weights s t) :
    Budget U (fun x => back (original x)) (s + (n+1)*(n+1) + (n+1) + (n+1)*((n+1)*2)) t := by
  let A := Slots n d q ⊕ Grid n
  let B := A ⊕ Row n
  let W (i j : Row n) : A := .inr (i,j)
  let a (i : Row n) : B := .inl (.inl (.inl (.inr i)))
  let b (i : Row n) : B := .inr i
  let V : Set (Data B) := {x | ∀ i, x (b i) ≠ 0}
  have hz := h.keepInputs.thenDF (df_total W).keepInputs
  have hv : Budget V (fun x i => x (a i) / x (b i)) (Fintype.card (Row n)) 0 :=
    Budget.divide a b (fun _ hx => hx)
  have he := hz.seqKeep hv (fun x _ i => (pos_norm (raw (original x)) i).ne')
  have hh := he.thenDF (df_dot (fun (_ : Row n) (i : Row n) => (Sum.inr i : B ⊕ Row n))
    (fun j i => .inl (.inl (W i j))))
  simp only [Row,Fintype.card_fin,add_zero] at hh
  apply hh.congr
  intro x j
  unfold back
  apply Finset.sum_congr rfl
  intro i _
  change original x (.inr i) / normRow (raw (original x)) i * weight (raw (original x)) i j =
    original x (.inr i) * prob (raw (original x)) i j
  unfold prob
  ring

end MatrixComplexity.MemoryRecomputationAttention
