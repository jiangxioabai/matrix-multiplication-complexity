import MatrixComplexityLean.ArithmeticFormula

/-!
# Work bounds for typed collections of scalar outputs

All witnesses are actual finite straight-line programs. The same operations
on named ports work for globally division-free programs and for programs
regular only on a specified set. Reindexing ports is free. Composition pays
for each program once, regardless of the number of downstream uses.
-/

noncomputable section

namespace MatrixComplexity.CircuitWork

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler
open ArithmeticInputCode ArithmeticFormula Set

abbrev Data (I : Type*) := I → ℝ

def Computes {I J : Type*} (df : Bool) (U : Set (Data I)) (f : Data I → Data J) (s : ℕ) : Prop :=
  ∃ c : Code I J, c.arithmeticCount ≤ s ∧ (df = true → c.DivisionFree) ∧
    ∀ x ∈ U, c.RegularAt x ∧ c.value x = f x

abbrev DF {I J : Type*} (f : Data I → Data J) (s : ℕ) := Computes true univ f s
abbrev EAC {I J : Type*} (U : Set (Data I)) (f : Data I → Data J) (s : ℕ) := Computes false U f s

variable {I J K L : Type*} {U U' : Set (Data I)} {V : Set (Data J)} {df : Bool}
  {f f' : Data I → Data J} {g : Data J → Data K} {h : Data I → Data K} {s t : ℕ}

theorem df_code {c : Code I J} (hc : c.DivisionFree) (he : ∀ x, c.value x = f x)
    (hs : c.arithmeticCount ≤ s) : DF f s :=
  ⟨c, hs, fun _ => hc, fun x _ =>
    ⟨c.program.standardRegularAt_of_divisionFree hc x, he x⟩⟩

theorem Computes.mono (hf : Computes df U f s) (hst : s ≤ t) : Computes df U f t := by
  obtain ⟨c, hc, hrest⟩ := hf
  exact ⟨c, hc.trans hst, hrest⟩

theorem Computes.restrict (hf : Computes df U f s) (hu : U' ⊆ U) : Computes df U' f s := by
  obtain ⟨c, hc, hd, hh⟩ := hf
  exact ⟨c, hc, hd, fun x hx => hh x (hu hx)⟩

theorem Computes.asEAC (hf : DF f s) (U : Set (Data I)) : EAC U f s := by
  obtain ⟨c, hc, _, hh⟩ := hf
  exact ⟨c, hc, by simp, fun x _ => hh x trivial⟩

theorem Computes.congrOn (hf : Computes df U f s) (he : ∀ x ∈ U, ∀ j, f x j = f' x j) :
    Computes df U f' s := by
  obtain ⟨c, hc, hd, hh⟩ := hf
  exact ⟨c, hc, hd, fun x hx => ⟨(hh x hx).1, (hh x hx).2.trans (funext (he x hx))⟩⟩

theorem Computes.congr (hf : Computes df U f s) (he : ∀ x j, f x j = f' x j) :
    Computes df U f' s := hf.congrOn (fun x _ => he x)

theorem Computes.view (hf : Computes df U f s) (ρ : K → J) :
    Computes df U (fun x k => f x (ρ k)) s := by
  obtain ⟨c, hc, hd, hh⟩ := hf
  exact ⟨c.view ρ, hc, hd, fun x hx => ⟨(hh x hx).1, funext fun k => congrFun (hh x hx).2 (ρ k)⟩⟩

theorem read [Fintype I] (df : Bool) (U : Set (Data I)) (ρ : J → I) :
    Computes df U (fun x j => x (ρ j)) 0 := by
  have h : Computes df U (fun x => x) 0 := by
    refine ⟨inputCode I, by simp, fun _ => inputCode_divisionFree, fun x _ => ⟨?_, ?_⟩⟩
    · exact (inputCode I).program.standardRegularAt_of_divisionFree inputCode_divisionFree x
    · funext; simp
  exact h.view ρ

theorem Computes.seqKeep (hf : Computes df U f s) (hg : Computes df V g t)
    (hm : MapsTo f U V) :
    Computes df U (fun x => Sum.elim (f x) (g (f x))) (s+t) := by
  obtain ⟨c, hc, hd, hce⟩ := hf
  obtain ⟨d, hd', he, hde⟩ := hg
  refine ⟨(c.inlineProgram d.program).view (Sum.elim Sum.inr (Sum.inl ∘ d.port)), ?_, ?_, ?_⟩
  · rw [Code.arithmeticCount_view, Code.inlineProgram_arithmeticCount]
    exact Nat.add_le_add hc hd'
  · intro hb
    rw [Code.divisionFree_view, Code.inlineProgram_divisionFree]
    exact ⟨hd hb, he hb⟩
  · intro x hx
    obtain ⟨hcr, hcv⟩ := hce x hx
    obtain ⟨hdr, hdv⟩ := hde (f x) (hm hx)
    constructor
    · rw [Code.regularAt_view, Code.inlineProgram_regularAt, hcv]
      exact ⟨hcr, hdr⟩
    · funext y
      cases y with
      | inl i => simp [hcv]
      | inr j =>
        rw [Code.value_view, Sum.elim_inr, Function.comp_apply, Code.inlineProgram_value_register,
          hcv]
        exact congrFun hdv j

theorem Computes.compOn (hf : Computes df U f s) (hg : Computes df V g t)
    (hm : MapsTo f U V) : Computes df U (fun x => g (f x)) (s+t) :=
  (hf.seqKeep hg hm).view Sum.inr

theorem Computes.thenDo (hf : Computes df U f s) (hg : Computes df univ g t) :
    Computes df U (fun x => g (f x)) (s+t) := hf.compOn hg (fun _ _ => trivial)

theorem Computes.pair [Fintype I] [Fintype J] (hf : Computes df U f s) (hh : Computes df U h t) :
    Computes df U (fun x => Sum.elim (f x) (h x)) (s+t) := by
  let V' : Set (Data (I ⊕ J)) := {x | (fun i => x (.inl i)) ∈ U}
  have ha := (read df U (id : I → I)).seqKeep hf (fun _ hx => hx)
  have hb := (read df V' (Sum.inl : I → I ⊕ J)).compOn hh (fun _ hx => hx)
  have hz := (ha.seqKeep hb (fun _ hx => hx)).view
    (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr : J ⊕ K → (I ⊕ J) ⊕ K)
  rw [zero_add, zero_add] at hz
  apply hz.congr
  intro x i
  cases i <;> rfl

theorem Computes.keepInputs [Fintype I] (hf : Computes df U f s) :
    Computes df U (fun x => Sum.elim x (f x)) s := by
  have H := (read df U (id : I → I)).seqKeep hf (fun _ hx => hx)
  rw [zero_add] at H
  exact H

theorem df_formula [Fintype I] [Fintype J] (p : J → Formula I) :
    DF (fun x j => (p j).value x) (∑ j, (p j).operations) := by
  let e := Fintype.equivFin J
  let c := inputCode I
  let d := emitFamily c id _ (p ∘ e.symm)
  obtain ⟨_, hv, hw, hd⟩ := emitFamily_spec c id _ (p ∘ e.symm)
  apply df_code (c := d.view (Sum.inl ∘ e))
  · exact hd.mpr inputCode_divisionFree
  · intro x
    funext j
    simp only [Code.value_view, Function.comp_apply, d, hv, Equiv.symm_apply_apply, c, id_eq,
      inputCode_value]
  · rw [Code.arithmeticCount_view, show d.arithmeticCount = _ from hw]
    simp only [c, inputCode_arithmeticCount, zero_add, Function.comp_apply]
    exact (Equiv.sum_comp e.symm (fun j => (p j).operations)).le

theorem df_formula_bound [Fintype I] [Fintype J] (p : J → Formula I)
    (hv : ∀ x j, (p j).value x = f x j) (hw : ∀ j, (p j).operations ≤ s) :
    DF f (Fintype.card J * s) := by
  apply ((df_formula p).congr hv).mono
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hw j)

theorem df_parallel [Fintype I] [Fintype J] {n : ℕ} (F : Fin n → Data I → Data J)
    (hF : ∀ i, DF (F i) s) : DF (fun x (p : Fin n × J) => F p.1 x p.2) (n*s) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact (read true univ (fun p : Fin 0 × J => Fin.elim0 p.1)).congr
      (fun _ p => Fin.elim0 p.1)
  | succ n ih =>
    have ht := ih (fun i => F i.succ) (fun i => hF i.succ)
    rw [Nat.succ_mul, Nat.add_comm (n*s) s]
    apply ((hF 0).pair ht |>.view (fun p : Fin (n+1) × J =>
      Fin.cases (Sum.inl p.2) (fun i => Sum.inr (i,p.2)) p.1)).congr
    rintro x ⟨i,j⟩
    refine Fin.cases ?_ (fun k => ?_) i <;> rfl

theorem df_family [Fintype I] [Fintype J] [Fintype K] (F : K → Data I → Data J)
    (hF : ∀ i, DF (F i) s) :
    DF (fun x (p : K × J) => F p.1 x p.2) (Fintype.card K*s) := by
  let e := Fintype.equivFin K
  have h0 := df_parallel (F ∘ e.symm) (fun i => hF (e.symm i))
  apply (h0.view (fun p : K × J => (e p.1,p.2))).congr
  intro x p
  simp

end MatrixComplexity.CircuitWork
