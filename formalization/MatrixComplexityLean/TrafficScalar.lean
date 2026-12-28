import MatrixComplexityLean.TrafficLoad

/-! # Three transfers suffice per scalar instruction even with two registers -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {q : Task X O} {S R W : State X O}

variable {A B C D E : Set (Scalar X)} {f g u : Scalar X}

theorem Job.thenOne (h : Job q A B s) (g : Job q (A ∪ B) C t) :
    Job q A (C ∪ B) (s+t) := by
  apply h.seq
  exact g.keep.relax Subset.rfl (by grind) le_rfl

theorem Job.pair (ha : f ∈ A) (hb : g ∈ A) (hm : AdmissibleMemory q.mem)
    (h : GateOp q.domain {f,g} u) : Job q A {u} 3 :=
  (Job.gate (show Small ({f,g} : Set (Scalar X)) 2 from
    (show Small ({g} : Set (Scalar X)) 1 from ⟨{g},by simp,by simp⟩).insert f) hm h).relax
      (by grind) Subset.rfl le_rfl

theorem Job.push {V : Fin (n+1) → Set (Scalar X)} {W : Fin n → Set (Scalar X)}
    (h : Job q A (⋃ i, W i) s) (g : Job q (A ∪ ⋃ i, W i) (V 0) t)
    (he : ∀ i, V i.succ = W i) : Job q A (⋃ i, V i) (s+t) := by
  apply (h.thenOne g).relax Subset.rfl _ le_rfl
  rintro f hf
  obtain ⟨i,hi⟩ := mem_iUnion.mp hf
  induction i using Fin.cases with
  | zero => exact Or.inl hi
  | succ i => exact Or.inr (mem_iUnion.mpr ⟨i,he i ▸ hi⟩)

theorem port_push (p : Data X → Data (Fin (n+1))) (b : Data X → Data (Fin n))
    (h : ∀ x i, p x i.succ = b x i) :
    ports p = insert (fun x => p x 0) (ports b) := by
  ext f
  constructor
  · rintro ⟨i,rfl⟩
    induction i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr ⟨i,(funext fun x => h x i).symm⟩
  · rintro (rfl|⟨i,rfl⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨i.succ,funext fun x => h x i⟩

theorem spill_program (hm : AdmissibleMemory q.mem) (ρ : Data X → Data I) (P : Program I n)
    (hr : ∀ x, P.StandardRegularAt (ρ x)) :
    Job q (ports ρ) (ports fun x => P.eval (ρ x)) (P.arithmeticCount*3) := by
  induction P with
  | empty =>
    apply Job.unit
    rintro f ⟨i,rfl⟩
    exact Fin.elim0 i
  | @push n P ins ih =>
    have hh := ih fun x => (hr x).1
    let v := fun i x => P.eval (ρ x) i
    let A := ports ρ ∪ ports (fun x => P.eval (ρ x))
    have get (i) : v i ∈ A := Or.inr ⟨i,rfl⟩
    rw [port_push _ (fun x => P.eval (ρ x)) (by
      intro x i; simp [Program.eval,Program.runWith]),Program.arithmeticCount,Nat.add_mul,
      ← singleton_union]
    apply hh.thenOne
    cases ins with
    | constant c =>
      apply Job.free
      intro S hs
      exact fun _ he => he.symm ▸ Or.inr ⟨c,rfl⟩
    | input i =>
      exact Job.unit (singleton_subset_iff.mpr (Or.inl ⟨i,rfl⟩))
    | add i j =>
      exact Job.pair (get i) (get j) hm (.add (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl)))
    | sub i j =>
      exact Job.pair (get i) (get j) hm (.sub (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl)))
    | unary op i =>
      by_cases ho : op = Unary.exp
      · subst op;exact Job.pair (get i) (get i) hm (.exp (Or.inl (Or.inl rfl)))
      have he (x) : op = Unary.log ∧ 0 < v i x := (hr x).2.resolve_left ho
      obtain rfl := (he 0).1
      exact Job.pair (get i) (get i) hm (.log (Or.inl (Or.inl rfl)) (fun x _ => (he x).2))
    | binary op i j =>
      by_cases ho : op = Binary.mul
      · subst op
        exact Job.pair (get i) (get j) hm (.mul (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl)))
      have he (x) : op = Binary.div ∧ v j x ≠ 0 := (hr x).2.resolve_left ho
      obtain rfl := (he 0).1
      exact Job.pair (get i) (get j) hm
        (.div (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl)) (fun x _ => (he x).2))

theorem spill_circuit (hm : AdmissibleMemory q.mem) {g : Data I → Data J} (ρ : Data X → Data I)
    (h : EAC univ g s) : Job q (ports ρ) (ports fun x => g (ρ x)) (s*3) := by
  obtain ⟨c,hc,_,hr⟩ := h
  apply (spill_program hm ρ c.program (fun x => (hr _ (mem_univ _)).1)).relax
    Subset.rfl _ (Nat.mul_le_mul_right _ hc)
  rintro f ⟨j,rfl⟩
  exact ⟨c.port j,funext fun x => congrFun (hr _ (mem_univ _)).2 j⟩

end MatrixComplexity.Communication
