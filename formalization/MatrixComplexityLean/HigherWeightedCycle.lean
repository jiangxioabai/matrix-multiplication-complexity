import MatrixComplexityLean.HigherSweepWork

/-! # Zero-cost padding of the second alphabet of the four-cycle -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open ArithmeticFormula Function
variable {j b l k : ℕ}

def Alias (f : Data X → ℝ) : Prop := (∀ x, f x = 0) ∨ ∃ i, ∀ x, f x = x i

theorem alias_work [Fintype X] [Fintype I] (f : Data X → Data I)
    (h : ∀ i, Alias (fun x => f x i)) : DF f 0 := by
  have hh (i) : ∃ p : Formula X, p.operations ≤ 0 ∧ ∀ x, p.value x = f x i := by
    rcases h i with hc|⟨j,hj⟩
    · exact ⟨.scalar 0,le_rfl,fun x => (hc x).symm⟩
    · exact ⟨.read j,le_rfl,fun x => (hj x).symm⟩
  choose p hp hq using hh
  simpa using df_formula_bound p (f:=f) (fun x i => hq i x) hp

def relabel (e : I ↪ J) (w : I → X) (x : Data X) (j : J) :=
  Function.extend e (fun i => x (w i)) (fun _ => 0) j

theorem relabel_at (e : I ↪ J) (w : I → X) (x : Data X) (i : I) :
    relabel e w x (e i) = x (w i) := e.injective.extend_apply _ _ _

theorem relabel_miss (e : I ↪ J) (w : I → X) (x : Data X) (j : J) (h : j ∉ Set.range e) :
    relabel e w x j = 0 := Function.extend_apply' _ _ _ h

theorem relabel_alias (e : I ↪ J) (w : I → X) (j : J) :
    Alias (fun x => relabel e w x j) := by
  by_cases h : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    exact Or.inr ⟨w i,fun _ => relabel_at _ _ _ _⟩
  · exact Or.inl fun _ => relabel_miss _ _ _ _ h

abbrev CycleVars (n m : ℕ) :=
  (Fin m × Row n m) ⊕ (Fin n × Pair m) ⊕ (Fin m × Row m n) ⊕ (Fin n × Pair n)
abbrev Walk (n m : ℕ) := Row m n × Row n m × Row n m

def monomial (x : Data (CycleVars n m)) (y : Walk n m) :=
  x (.inl (y.1.1,y.2.1.1,y.2.2.2)) * x (.inr (.inl (y.1.2,y.2.2.2,y.2.1.2))) *
    (x (.inr (.inr (.inl (y.1.1,y.2.1.2,y.2.2.1)))) *
     x (.inr (.inr (.inr (y.1.2,y.2.2.1,y.2.1.1)))))

def weightedCycle (x : Data (CycleVars n m)) := ∑ y, monomial x y

def splitAlphabet (e : Fin n ↪ Row j b) (x : Data (CycleVars n m)) : Data (Raw n m j b)
  | .inl y => x (.inl y)
  | .inr (.inl (z,p)) => relabel e (fun t => .inr (.inl (t,p))) x z
  | .inr (.inr (.inl y)) => x (.inr (.inr (.inl y)))
  | .inr (.inr (.inr (z,p))) => relabel e (fun t => .inr (.inr (.inr (t,p)))) x z

theorem split_correct (e : Fin n ↪ Row j b) (x : Data (CycleVars n m)) :
    weightedCycle x = (unpack (splitAlphabet e x)).value := by
  let f (a : Row m n) := ((e a.2).2,a.1,(e a.2).1)
  have hf : Injective f := by
    intro a c h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext h.2.1 (e.injective (Prod.ext h.2.2 h.1))
  rw [weightedCycle,Four.value,← Fintype.sum_prod_type',Fintype.sum_prod_type (α₁:=Row m n)]
  apply Fintype.sum_of_injective f hf
  · rintro ⟨v,i,h⟩ hv
    have hh : (h,v) ∉ Set.range e := by
      rintro ⟨t,ht⟩
      exact hv ⟨(i,t),by simp [f,ht]⟩
    simp [Four.cycle,unpack,splitAlphabet,relabel_miss _ _ _ _ hh]
  · intro a
    rw [Four.cycle_full,Fintype.sum_prod_type]
    simp [monomial,f,unpack,splitAlphabet,relabel_at]

theorem weighted_work (S : Crossing m j l) (hn : n ≤ j*b) :
    DF (fun (x : Data (CycleVars n m)) (_ : Unit) => weightedCycle x)
      (crossWork n m j b l) := by
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Row j b) by simpa using hn)
  have hh : DF (splitAlphabet e (m:=m)) 0 := by
    apply alias_work
    rintro (y|⟨z,p⟩|y|⟨z,p⟩)
    · exact Or.inr ⟨.inl y,fun _ => rfl⟩
    · exact relabel_alias (X:=CycleVars n m) e (fun t => .inr (.inl (t,p))) z
    · exact Or.inr ⟨.inr (.inr (.inl y)),fun _ => rfl⟩
    · exact relabel_alias (X:=CycleVars n m) e (fun t => .inr (.inr (.inr (t,p)))) z
  have hw := hh.thenDo (cross_work S)
  rw [zero_add] at hw
  exact hw.congr fun x _ => (split_correct e x).symm

end MatrixComplexity.TensorAttention
