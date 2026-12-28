import MatrixComplexityLean.RidgePaired

/-! # Selecting independent field elements using differential witnesses -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

open PreprocessedAttention MatrixProductVerification.ReverseCompiler

variable {P E : Type} [Field E] [Algebra ℝ E] [Algebra ℝ K] [Fintype X]
  {U : Set (X → ℝ)} {x₀ : X → ℝ} {A : Chart U E} {V : Filtered P K}
  {D : Frame I J L K} {S T : Bank I J L K} {n : ℕ}

inductive Separated (b : X → E) : Set E → Prop where
 | empty : Separated b ∅
 | push {s : Set E} {z : E} (h : Separated b s) (δ : Diff E) (hb : ∀ i, δ (b i) = 0)
     (hs : ∀ y ∈ s, δ y = 0) (hz : δ z ≠ 0) : Separated b (insert z s)

def New (b : X → E) (u : Fin n → E) (i : Fin n) : Prop :=
  ∃ δ : Diff E, (∀ a, δ (b a) = 0) ∧ (∀ j, i < j → δ (u j) = 0) ∧ δ (u i) ≠ 0

theorem select (b : X → E) (u : Fin n → E) :
    ∃ s : Set E, Separated b s ∧ s ⊆ range u ∧ ∀ i, New b u i → u i ∈ s := by
  induction n with
  | zero => exact ⟨∅,.empty,empty_subset _,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨s,hs,hr,hm⟩ := ih (fun i => u i.succ)
    have hsub : s ⊆ range u := by
      intro x hx; obtain ⟨j,rfl⟩ := hr hx; exact ⟨_,rfl⟩
    have hnext (i : Fin n) (hi : New b u i.succ) : u i.succ ∈ s := by
      obtain ⟨d,hb,hp,hn⟩ := hi
      exact hm i ⟨d,hb,fun j hij => hp j.succ (Fin.succ_lt_succ_iff.mpr hij),hn⟩
    by_cases h : New b u 0
    · obtain ⟨d,hb,hp,hn⟩ := h
      refine ⟨insert (u 0) s,hs.push d hb ?_ hn,insert_subset (mem_range_self _) hsub,?_⟩
      · intro x hx
        obtain ⟨j,rfl⟩ := hr hx
        exact hp j.succ (Fin.succ_pos _)
      · exact Fin.cases (fun _ => mem_insert _ _) fun i hi => mem_insert_of_mem _ (hnext i hi)
    · exact ⟨s,hs,hsub,Fin.cases (fun hn => (h hn).elim) hnext⟩

def inputs (A : Chart U E) (i : X) := A.val (fun x => x i)

def wire (Q : Source X n) (i : Fin n) : Scalar X := fun x => Q.toProgram.eval x i

def values (A : Chart U E) (Q : Source X n) (i : Fin n) := A.val (wire Q i)

def Chosen (A : Chart U E) (σ : E →ₐ[ℝ] K) (V : Filtered P K) (D : Frame I J L K)
    (Q : Source X n) : Prop :=
  ∀ i, New (inputs A) (values A Q) i → V.Frozen D (σ (values A Q i))

variable {Q : Source X n} {σ : E →ₐ[ℝ] K} {g : Instruction X n}

theorem Chosen.tail (h : Chosen A σ V D (Q.push g)) : Chosen A σ V D Q := by
  rintro i ⟨d,hb,hp,hn⟩
  apply h i.succ
  refine ⟨d,hb,?_,hn⟩
  exact Fin.cases (fun hi => (Fin.not_lt_zero _ hi).elim)
    (fun j hij => hp j (Fin.succ_lt_succ_iff.mp hij))

abbrev Regular (U : Set (Data X)) (Q : Source X n) :=
  ∀ x ∈ U, Q.toProgram.StandardRegularAt x

theorem analytic (h : Regular U Q) (i : Fin n) : On U (wire Q i) :=
  fun x hx => Q.toProgram.analyticAt_eval x (h x hx) i

abbrev Variations (A : Chart U E) (x₀ : X → ℝ) :=
  ∀ θ : Scalar X →ₗ[ℚ] ℝ, ∃ δ : Diff E, Variation A x₀ θ δ

def Complete (B : Chart U K) (V : Filtered P K) (D : Frame I J L K)
    (S : Bank I J L K) (Q : Source X n) : Prop :=
  (∀ i, V.Ready D S (B.val (wire Q i))) ∧
  (∀ j ∈ expLogTracePorts Q, Paired B V D S (wire Q j))

theorem Complete.mono {B : Chart U K} (h : Complete B V D S Q) (he : S ⊆ T) :
    Complete B V D T Q :=
  ⟨fun i => (h.1 i).mono he,fun j hj => (h.2 j hj).mono he⟩

theorem Complete.push {B : Chart U K} (h : Complete B V D S Q)
    (he : S ⊆ T) (h0 : V.Ready D T (B.val (wire (Q.push g) 0)))
    (ht : ∀ j ∈ gateTracePorts g, Paired B V D T (wire (Q.push g) j)) :
    Complete B V D T (Q.push g) := by
  refine ⟨Fin.cases h0 (h.mono he).1,?_⟩
  intro j hj
  rw [expLogTracePorts,List.mem_append] at hj
  rcases hj with hj|hj
  · exact ht j hj
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
    exact (h.mono he).2 a ha

theorem Chosen.alternative (h : Chosen A σ V D (Q.push g))
    (ha : Variations A x₀) (ho : IsOpen U) (hx : x₀ ∈ U) (hr : Regular U Q)
    (hc : Complete (liftChart A σ) V D S Q)
    (f : Scalar X)
    (test : ∀ (δ : Diff E) (θ : Scalar X →ₗ[ℚ] ℝ), Variation A x₀ θ δ →
      (∀ i, δ (values A Q i) = 0) → δ (values A (Q.push g) 0) = 0 → θ (shift U x₀ f) = 0) :
    V.Frozen D ((liftChart A σ).val (wire (Q.push g) 0)) ∨ Paired (liftChart A σ) V D S f := by
  by_cases hn : New (inputs A) (values A (Q.push g)) 0
  · exact Or.inl (h 0 hn)
  right
  apply Paired.span (F:=sourceTrace Q id) ho hx (fun i =>
    hc.2 _ (List.get_mem _ _))
  apply rational_span
  intro θ ht
  obtain ⟨δ,hδ⟩ := ha θ
  have hs (i : Fin n) : δ (values A Q i) = 0 := (hδ.stationary Q hr ht i).stationary
  apply test δ θ hδ hs
  by_contra he
  exact hn ⟨δ,hδ.input,Fin.cases (fun hi => (lt_irrefl _ hi).elim) (fun i _ => hs i),he⟩

end MatrixComplexity.RidgePrediction
