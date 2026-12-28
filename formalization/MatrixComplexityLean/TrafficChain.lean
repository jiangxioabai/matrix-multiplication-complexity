import MatrixComplexityLean.TrafficAdjoints

/-! # Forward checkpoints followed by all pullbacks in reverse order -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {Q : Task Y Z} {ρ : Data Y → Data X}
  {q : Task X O} {S R : State X O}
  {A B : Set (Scalar X)} {P V : Set (Scalar Y)}

def inputSet (ρ : Data Y → Data X) := baseVal ρ '' range coord

def Checks (Q : Task Y Z) (ρ : Data Y → Data X) (S : State X O) (F : Sweep X Y) :=
  ∀ z ∈ Q.domain, ∀ p : ℝ → Data X, p 0 = ρ z → ∀ w : Table X,
    (∀ i, HasDerivAt (fun t => p t i) (w (coord i)) 0) →
    ∀ f ∈ live S, HasDerivAt (fun t => f (p t)) (F z w f) 0

def sweepSeq (F G : Sweep X Y) : Sweep X Y := fun z => (G z).comp (F z)
def phaseBudget (M : ℕ) := 4*(2*M)+2

def Chain (Q : Task Y Z) (ρ : Data Y → Data X) (m : ℕ) (S : State X O) (n : ℕ) :=
  ∃ (F : Sweep X Y) (P : Set (Scalar Y)), Checks Q ρ S F ∧ baseVal ρ '' live S ⊆ P ∧
    Job Q (inputSet ρ) P (n*phaseBudget m) ∧
    ∀ L, Job Q (P ∪ range (testAt L)) (range (testAt (back F L))) (n*phaseBudget m)

theorem Chain.start : Chain Q ρ M (initial X O) 0 := by
  rw [Chain,zero_mul]
  refine ⟨fun _ => LinearMap.id,inputSet ρ,?_,?_,Job.unit Subset.rfl,fun _ => Job.unit subset_union_right⟩
  · intro z hz p hp w hw f hf
    rcases hf with h|⟨i,rfl⟩
    · exact False.elim h
    · exact hw i
  · simp [live,initial,inputSet]

theorem Chain.push (hρ : MapsTo ρ Q.domain q.domain) (hm : 5*(2*q.mem)+7 ≤ Q.mem)
    (h : Chain Q ρ q.mem S p) (hx : Piece q S R A B) : Chain Q ρ q.mem R (p+1) := by
  obtain ⟨A',hA,cA⟩ := hx.count.finset
  obtain ⟨B',hB,cB⟩ := hx.replay.size.finset
  subst A B
  obtain ⟨D,hD,hr⟩ := hx.replay.tangent hρ
  obtain ⟨F,P,hd,hS,hs,ht⟩ := h
  let G := sweep A' B' D
  let V := baseVal ρ '' ↑B'
  have hi := (image_mono hx.start).trans hS
  rw [Chain,Nat.succ_mul]
  refine ⟨sweepSeq F G,P ∪ V,?_,?_,?_,?_⟩
  · intro z hz u hu w hw f hf
    have hf' := hd z hz u hu w hw
    change HasDerivAt _ (if f ∈ B' then ∑ i ∈ A', D f i z * F z w i else F z w f) _
    split
    · exact hD _ (by assumption) z hz u hu _ fun i hi => hf' _ (hx.start hi)
    · exact hf' _ ((hx.final hf).resolve_right (by assumption))
  · rintro _ ⟨f,hf,rfl⟩
    rcases hx.final hf with h|h
    · exact Or.inl (hS ⟨_,h,rfl⟩)
    · exact Or.inr ⟨f,h,rfl⟩
  · have h1 := (save_job hr hx.count hx.replay.size hm).relax hi Subset.rfl le_rfl
    exact hs.seq (h1.keep.relax subset_union_right Subset.rfl le_rfl)
  · intro L
    rw [Nat.add_comm]
    have h2 := pull_job hr hx.count hx.replay.size hm L
    let W := (P ∪ V) ∪ range (testAt L)
    have h3 : Job Q W (range (testAt (back G L))) (phaseBudget q.mem) :=
      h2.relax (union_subset_union (hi.trans subset_union_left) Subset.rfl) Subset.rfl le_rfl
    exact h3.seq ((ht (back G L)).relax
      (union_subset_union (subset_union_left.trans subset_union_left) Subset.rfl) Subset.rfl le_rfl)

theorem reverse_chain (hρ : MapsTo ρ Q.domain q.domain)
    (hm : 5*(2*q.mem)+7 ≤ Q.mem) (hp : 0 < q.mem)
    (h : Run q (initial X O) R t) :
    ∃ p, p*q.mem ≤ t+q.mem ∧ Chain Q ρ q.mem R p := by
  obtain ⟨p,hp,h⟩ := h.parts hp (initial_sound q) (Chain Q ρ q.mem)
    0 Chain.start (fun hx h => h.push hρ hm hx)
  exact ⟨p,hp.bound,by simpa using h⟩

end MatrixComplexity.Communication
