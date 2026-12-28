import MatrixComplexityLean.TrafficLayers

/-! # Outgoing quadratic channels and the cubic transport invariant -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

open AnalyticTaylor
open ExactPolynomialAttention.JetCircuit (line line_zero line_continuous line_germ)
variable {A₁ A₂ A₃ B₁ B₂ B₃ : Layer Y} {π : Frame X Y} {F G : Scalar X}

variable {q : Task X O} {S R W : State X O}

variable {H L D E P Q U : Layer Y}

/-- At most 2M first forms and 2M independent outputs for each phase.
The second component records all quadratic terms, even those never
spilled. The third also includes products of the retained quadratic
channels with arbitrary linear forms. -/
inductive Book (Y : Type) (M : ℕ) : ℕ → Layer Y → Layer Y → Layer Y → Prop
  | nil : Book Y M 0 ⊥ ⊥ ⊥
  | append {p : ℕ} {H L D : Layer Y} {A B : Set (Data Y → ℝ)}
      (prev : Book Y M p H L D)
      (ha : Small A (2*M)) (hb : Small B (2*M))
      (hl : Submodule.span ℝ A ≤ linear Y)
      (hq : Submodule.span ℝ B ≤ Submodule.span ℝ A * Submodule.span ℝ A) :
      Book Y M (p+1) (H ⊔ Submodule.span ℝ B)
        (L ⊔ Submodule.span ℝ A * Submodule.span ℝ A)
        (D ⊔ (Submodule.span ℝ A * (Submodule.span ℝ A * Submodule.span ℝ A) ⊔
          linear Y * Submodule.span ℝ B))

theorem Book.bounds (h : Book Y M p H L D) : H ≤ L ∧ linear Y * H ≤ D := by
  induction h with
  | nil => simp
  | append _ _ _ _ hq ih =>
    refine ⟨sup_le_sup ih.1 hq,?_⟩
    rw [Submodule.mul_sup]
    exact sup_le_sup ih.2 le_sup_right

theorem local_closed (h : Book Y M p H L D) (hu : U ≤ linear Y) :
    Closed U (H ⊔ U*U) (D ⊔ U*(U*U)) := by
  refine ⟨le_sup_right,?_⟩
  rw [Submodule.mul_sup]
  exact sup_le_sup ((mul_le_mul' hu (le_refl H)).trans h.bounds.2) le_rfl

theorem inventory (A : Set (Scalar X)) (hs : Small A (2*M))
    (h : ∀ f ∈ A, component π 2 f ∈ H ⊔ U*U) :
    ∃ B : Set (Data Y → ℝ), Small B (2*M) ∧ Submodule.span ℝ B ≤ U*U ∧
      ∀ f ∈ A, component π 2 f ∈ H ⊔ Submodule.span ℝ B := by
  have hh (f : Scalar X) : ∃ g, g ∈ U*U ∧ (f ∈ A → component π 2 f - g ∈ H) := by
    by_cases hf : f ∈ A
    · obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp (h f hf)
      exact ⟨b,hb,fun _ => by rw [← he,add_sub_cancel_right];exact ha⟩
    · exact ⟨0,Submodule.zero_mem _,fun h => False.elim (hf h)⟩
  choose g hg hg' using hh
  refine ⟨_,hs.image g,Submodule.span_le.mpr ?_,?_⟩
  · rintro _ ⟨f,_,rfl⟩
    exact hg f
  · intro f hf
    exact Submodule.mem_sup.mpr ⟨_,hg' f hf,g f,Submodule.subset_span ⟨_,hf,rfl⟩,sub_add_cancel _ _⟩

def Accounts (π : Frame X Y) (M : ℕ) (S : State X O) (p : ℕ) :=
  ∃ H L D, Book Y M p H L D ∧
    (∀ f ∈ S.fast ∪ S.slow, Has π (linear Y) H D f) ∧
    (∀ f ∈ S.history, Has π (linear Y) L ⊤ f)

theorem Accounts.start (π : Frame X Y) : Accounts π M (initial X O) 0 := by
  refine ⟨_,_,_,.nil,?_,?_⟩
  · simp only [initial,empty_union]
    rintro _ ⟨i,rfl⟩
    exact has_coord π i
  · rintro _ ⟨i,rfl⟩
    exact has_coord π i

theorem Accounts.next (h : Accounts π q.mem S p)
    {A B : Set (Scalar X)} (g : Phase q S R A B) (hx : π.base ∈ q.domain) :
    Accounts π q.mem R (p+1) := by
  obtain ⟨H,L,D,hB,hm,hh⟩ := h
  let U := Submodule.span ℝ (component π 1 '' A)
  have hu : U ≤ linear Y := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    exact (hm f (g.input hf)).one
  have ha (f) (hf : f ∈ A) : Has π U (H ⊔ U*U) (D ⊔ U*(U*U)) f := by
    have he := hm f (g.input hf)
    exact ⟨he.analytic,Submodule.subset_span ⟨f,hf,rfl⟩,
      (le_sup_left : H ≤ H ⊔ U*U) he.two,(le_sup_left : D ≤ D ⊔ U*(U*U)) he.three⟩
  have hi := fun f (hf : f ∈ Generated q.domain A) => propagate hx (local_closed hB hu) ha hf
  obtain ⟨B',hb,hb',he⟩ := inventory B g.outgoing (fun f hf => (hi f (g.generated hf)).two)
  refine ⟨_,_,_,hB.append (g.incoming.image _) hb hu hb',?_,?_⟩
  · intro f hf
    rcases g.stored hf with h|h
    · exact (hm _ h).weaken le_rfl le_sup_left le_sup_left
    · have h' := hi f (g.generated h)
      exact ⟨h'.analytic,hu h'.one,he _ h,(sup_le_sup (le_refl D)
        (le_sup_left : U*(U*U) ≤ U*(U*U) ⊔ linear Y * Submodule.span ℝ B')) h'.three⟩
  · intro f hf
    rcases g.internal hf with h|h
    · exact (hh _ h).weaken le_rfl le_sup_left le_rfl
    · exact (hi _ h).weaken hu (sup_le_sup hB.bounds.1 le_rfl) le_top

theorem Run.account (h : Run q (initial X O) R t) (hm : 0 < q.mem) (hx : π.base ∈ q.domain) :
    ∃ p, Count q.mem t p ∧ Accounts π q.mem R p := by
  simpa using h.phases hm (initial_sound q) (Accounts π q.mem) 0 (Accounts.start π)
    (fun g hh => hh.next g hx)

end MatrixComplexity.Communication
