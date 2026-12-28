import MatrixComplexityLean.CircuitTransposition
import MatrixComplexityLean.CircuitOutputCount
import MatrixComplexityLean.PolynomialAttentionFeatureCircuits
import MatrixComplexityLean.PolynomialAttentionRestriction

/-!
# Distinct monomials, moments and independent-coefficient evaluation

A monomial of total degree at most r is represented extensionally by the
function of a row obtained by multiplying at most r coordinates, with
repetitions. The image type identifies all permutations, so it gives one
input per distinct monomial, even for mixed and repeated powers.
-/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention.Multipoint

open CircuitWork ArithmeticFormula PolynomialKernelFeatures Set Filter

abbrev Slot (d r : ℕ) := Σ k : Fin (r+1), Tuples d k.val
variable {N d r s : ℕ}

def evalSlot (p : Slot d r) (x : Data (Fin d)) := tensorPowerFeature x p.2
def Mon (d r : ℕ) := ↥(Set.range (evalSlot (d := d) (r := r)))

def mon (p : Slot d r) : Mon d r := ⟨evalSlot p,p,rfl⟩

theorem mon_onto : Function.Surjective (mon (d := d) (r := r)) := by
  rintro ⟨_,p,rfl⟩
  exact ⟨p,rfl⟩

instance : Fintype (Mon d r) := by classical exact Fintype.ofSurjective mon mon_onto

def oneMon (d r : ℕ) : Mon d r := mon ⟨0,Fin.elim0⟩
def variableMon (hr : 1 ≤ r) (b : Fin d) : Mon d r :=
  mon ⟨⟨1,by omega⟩,fun _ => b⟩

@[simp] theorem oneMon_apply (x : Data (Fin d)) : (oneMon d r).val x = 1 := by
  change (∏ i : Fin 0, x (Fin.elim0 i)) = _
  simp

@[simp] theorem variableMon_apply (hr : 1 ≤ r) (b : Fin d) (x : Data (Fin d)) :
    (variableMon hr b).val x = x b := by
  change (∏ _ : Fin 1, x b) = _
  simp

@[simp] theorem ones (m : Mon d r) : m.val (fun _ => 1) = 1 := by
  obtain ⟨p,rfl⟩ := mon_onto m
  simp [mon,evalSlot,tensorPowerFeature]

def entry (z : Data (Rows N d)) (m : Mon d r) (i : Fin N) := m.val (fun a => z (i,a))

def moments (N d r : ℕ) := applyMatrix (entry (N := N) (d := d) (r := r))
def evaluate (N d r : ℕ) := applyMatrix (fun z (i : Fin N) (m : Mon d r) => entry z m i)

def T (N d r : ℕ) := minimumDF (moments N d r)
def E (N d r : ℕ) := minimumDF (evaluate N d r)

private theorem prod_degree {I : Type} (k : ℕ) (p : Fin k → I) :
    LineDegree (fun x => ∏ i, x (p i)) k := by
  induction k with
  | zero => simpa using (LineDegree.const (I := I) 1)
  | succ k ih =>
    simp only [Fin.prod_univ_succ]
    exact ((LineDegree.coord (p 0)).mul (ih fun i => p i.succ)).mono (by omega)

theorem mon_degree {I : Type} (p : Fin d → I) (m : Mon d r) :
    LineDegree (fun z => m.val (fun b => z (p b))) r := by
  obtain ⟨a,rfl⟩ := mon_onto m
  exact (prod_degree a.1.val (fun i => p (a.2 i))).mono (Nat.le_of_lt_succ a.1.isLt)

private theorem mon_formula {I : Type} (p : Fin d → I) (m : Mon d r) :
    ∃ f : Formula I, ∀ z, f.value z = m.val (fun b => z (p b)) := by
  obtain ⟨⟨k,a⟩,rfl⟩ := mon_onto m
  have h (l : ℕ) (f : Fin l → I) : ∃ g : Formula I, ∀ z, g.value z = ∏ i, z (f i) := by
    induction l with
    | zero => exact ⟨.scalar 1,by simp [Formula.value]⟩
    | succ l ih =>
      obtain ⟨g,hg⟩ := ih fun i => f i.succ
      exact ⟨.binary .mul (.read (f 0)) g,fun z =>
        by simp [Formula.value,Operation.value,hg,Fin.prod_univ_succ]⟩
  exact h _ (fun i => p (a i))

theorem T_attained (N d r : ℕ) : DF (moments N d r) (T N d r) := by
  choose p hp using fun (i : Fin N) (m : Mon d r) =>
    mon_formula (I := Rows N d ⊕ Fin N) (fun b => .inl (i,b)) m
  let f := fun m : Mon d r => Formula.total fun i => Formula.binary .mul (p i m) (.read (.inr i))
  apply csInf_mem (s := {s | DF (moments N d r) s})
  refine ⟨_,(df_formula f).congr ?_⟩
  intro z m
  simp [f,Formula.value,Operation.value,hp,moments,applyMatrix,entry]

theorem E_attained (N d r : ℕ) : DF (evaluate N d r) (E N d r) := by
  choose p hp using fun (i : Fin N) (m : Mon d r) =>
    mon_formula (I := Rows N d ⊕ Mon d r) (fun b => .inl (i,b)) m
  let f := fun i : Fin N => Formula.total fun m => Formula.binary .mul (p i m) (.read (.inr m))
  apply csInf_mem (s := {s | DF (evaluate N d r) s})
  refine ⟨_,(df_formula f).congr ?_⟩
  intro z i
  simp [f,Formula.value,Operation.value,hp,evaluate,applyMatrix,entry]

private theorem moment_not_read (hN : 2 ≤ N) (m : Mon d r) (p : Rows N d ⊕ Fin N) :
    ∃ x, moments N d r x m ≠ x p := by
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  exact ⟨fun _ => 1, by simpa [moments,applyMatrix,entry] using hn.ne'⟩

theorem distinct_moments (hN : 2 ≤ N) (h : DF (moments N d r) s) :
    Fintype.card (Mon d r) ≤ s := by
  letI : NeZero N := ⟨by omega⟩
  let Z (x : Data (Fin d)) : Data (Rows N d ⊕ Fin N) :=
    Sum.elim (fun p => x p.2) (fun i => if i = 0 then 1 else 0)
  have he (x : Data (Fin d)) (m : Mon d r) : moments N d r (Z x) m = m.val x := by
    simp [moments,applyMatrix,entry,Z]
  apply distinct_outputs (h.asEAC _) _ (moment_not_read hN)
  · intro m
    refine ⟨Z (fun _ => 1),0,?_⟩
    rw [he (fun _ => 1) m,ones]
    simp [moments,applyMatrix]
  · intro a b hab
    apply Subtype.ext
    funext x
    exact (he x a).symm.trans ((congrFun hab (Z x)).trans (he x b))

theorem moment_inputs (hN : 2 ≤ N) (hr : 1 ≤ r) (h : DF (moments N d r) s) :
    N*d+N ≤ 2*s := by
  have H := fanin_bound (b := 0) univ_mem (h.asEAC univ)
  simp only [Fintype.card_sum,Rows,Fintype.card_prod,Fintype.card_fin] at H
  apply H _ (moment_not_read hN)
  · rintro (⟨i,b⟩|i)
    · refine ⟨variableMon hr b,fun _ => 1,
        fun p => if p = .inl (i,b) then 0 else 1,fun p hp => by simp [hp],?_⟩
      simp only [moments,applyMatrix,entry,Function.comp_apply,variableMon_apply,
        Sum.inl.injEq,Prod.mk.injEq,and_true,reduceCtorEq,if_false,mul_one]
      rw [← sub_ne_zero,← Finset.sum_sub_distrib]
      simp [sub_ite]
    · refine ⟨oneMon d r,fun p => if p = .inr i then 1 else 0,0,fun p hp => by simp [hp],?_⟩
      simp [moments,applyMatrix,entry]
  · intro m
    apply LineDegree.analytic (D := r+1)
    exact LineDegree.total Finset.univ
      (fun i (z : Data (Rows N d ⊕ Fin N)) => m.val (fun b => z (.inl (i,b))) * z (.inr i))
      (fun i _ => (mon_degree _ m).mul (LineDegree.coord _))

theorem evaluator_inputs (hN : 2 ≤ N) (hd : 1 ≤ d) (hr : 1 ≤ r) (h : DF (evaluate N d r) s) :
    N*d+Fintype.card (Mon d r) ≤ 2*s := by
  classical
  letI : NeZero N := ⟨by omega⟩
  letI : NeZero d := ⟨by omega⟩
  have hne : variableMon hr (0 : Fin d) ≠ oneMon d r := by
    intro hh
    have he := congrArg (fun m : Mon d r => m.val (fun _ => 0)) hh
    simp at he
  have hm : 1 < Fintype.card (Mon d r) :=
    Fintype.one_lt_card_iff.mpr ⟨_,_,hne⟩
  have H := fanin_bound (b := 0) univ_mem (h.asEAC univ)
  simp only [Fintype.card_sum,Rows,Fintype.card_prod,Fintype.card_fin] at H
  apply H
  · intro i
    apply LineDegree.analytic (D := r+1)
    exact LineDegree.total Finset.univ
      (fun m (z : Data (Rows N d ⊕ Mon d r)) => m.val (fun b => z (.inl (i,b))) * z (.inr m))
      (fun m _ => (mon_degree _ m).mul (LineDegree.coord _))
  · intro i p
    refine ⟨fun _ => 1,?_⟩
    have ht : 1 < (Fintype.card (Mon d r):ℝ) := by exact_mod_cast hm
    simpa [evaluate,applyMatrix,entry] using ht.ne'
  · rintro (⟨i,b⟩|m)
    · let Z (a : ℝ) : Data (Rows N d ⊕ Mon d r) :=
        Sum.elim (fun p => if p=(i,b) then a else 0) (fun m => if m=variableMon hr b then 1 else 0)
      refine ⟨i,Z 1,Z 0,?_,?_⟩
      · rintro (p|m) hp <;> simp_all only [Z,Sum.elim_inl,Sum.elim_inr,ne_eq,Sum.inl.injEq,if_false]
      · simp [evaluate,applyMatrix,entry,Z]
    · let Z (a : ℝ) : Data (Rows N d ⊕ Mon d r) :=
        Sum.elim (fun _ => 1) (fun t => if t=m then a else 0)
      refine ⟨0,Z 1,Z 0,?_,?_⟩
      · rintro (p|t) hp <;> simp_all only [Z,Sum.elim_inl,Sum.elim_inr,ne_eq,Sum.inr.injEq,if_false]
      · simp [evaluate,applyMatrix,entry,Z]

/-- Theorem C.1, both transpositions with uniform constants. -/
theorem transpositions (hN : 2 ≤ N) (hd : 1 ≤ d) (hr : 1 ≤ r) :
    E N d r ≤ transposeFactor r * T N d r ∧ T N d r ≤ transposeFactor r * E N d r := by
  have h₁ := T_attained N d r
  have h₂ := E_attained N d r
  have ht := moment_inputs hN hr h₁
  have hc := distinct_moments hN h₁
  have he := evaluator_inputs hN hd hr h₂
  have hn : N ≤ N*d := by simpa using Nat.mul_le_mul_left N hd
  constructor
  · apply minimumDF_le
    exact transpose_df entry h₁ (fun m i => mon_degree (fun b => (i,b)) m)
      (by simp only [Rows,Fintype.card_prod,Fintype.card_fin]; omega) (by omega)
  · apply minimumDF_le
    exact transpose_df (fun z i m => entry z m i) h₂ (fun i m => mon_degree (fun b => (i,b)) m)
      (by simp only [Rows,Fintype.card_prod,Fintype.card_fin]; omega) (by omega)

end MatrixComplexity.ExactPolynomialAttention.Multipoint
