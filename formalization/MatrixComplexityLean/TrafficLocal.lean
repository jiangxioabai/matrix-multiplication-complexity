import MatrixComplexityLean.TrafficJobs

/-! # Scratch registers for sums, products and normalized exponentials -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {q : Task X O} {S R W : State X O}

variable {A B C D E : Set (Scalar X)} {f g u : Scalar X}

def Local (q : Task X O) (A : Set (Scalar X)) (m : ℕ) (f : Scalar X) :=
  ∀ (S : State X O) (s : ℕ), A ⊆ S.fast → Small S.fast s → s+m ≤ q.mem →
    ∃ R, Run q S R 0 ∧ R.fast = insert f S.fast

theorem Local.space (h : Local q A m f) (he : m ≤ n) : Local q A n f := by
  intro S s hs hS hm
  exact h _ _ hs hS (by omega)

theorem Local.atom (hf : Available A f) : Local q A 1 f := by
  intro S s h hS hm
  exact ⟨_,Run.snoc .nil (.gate (.copy (available_mono hf h)) Subset.rfl
    ((hS.insert _).mono Subset.rfl hm)),rfl⟩

theorem Local.literal (c : ℝ) : Local q A 1 (fun _ => c) := .atom (Or.inr ⟨_,rfl⟩)

theorem Local.skip (hf : f ∈ A) : Local q A 0 f := by
  intro S s h _ _
  exact ⟨S,.nil,(insert_eq_of_mem (h hf)).symm⟩

theorem Local.binary (hf : Local q A m f) (hg : Local q A n g)
    (h : ∀ B, f ∈ B → g ∈ B → GateOp q.domain B u) :
    Local q A (max m (n+1)) u := by
  intro S s hs hS hm
  obtain ⟨R,hr,he⟩ := hf S s hs hS (by omega)
  have ha : S.fast ⊆ R.fast := he.symm ▸ subset_insert _ _
  obtain ⟨W,hw,hg⟩ := hg R (s+1) (hs.trans ha) (by rw [he];exact hS.insert f) (by omega)
  have hh : GateOp q.domain W.fast u := h _ (by rw [hg,he];simp) (by rw [hg];simp)
  exact ⟨_,(hr.trans hw).snoc (.gate hh (Set.insert_subset_insert (by rw [hg];grind))
    ((hS.insert u).mono Subset.rfl (by omega))),rfl⟩

theorem Local.add (hf : Local q A m f) (hg : Local q A n g) :
    Local q A (max m (n+1)) (f+g) := hf.binary hg fun _ a b => .add (Or.inl a) (Or.inl b)

theorem Local.sub (hf : Local q A m f) (hg : Local q A n g) :
    Local q A (max m (n+1)) (f-g) := hf.binary hg fun _ a b => .sub (Or.inl a) (Or.inl b)

theorem Local.mul (hf : Local q A m f) (hg : Local q A n g) :
    Local q A (max m (n+1)) (f*g) := hf.binary hg fun _ a b => .mul (Or.inl a) (Or.inl b)

theorem Local.div (hf : Local q A m f) (hg : Local q A n g)
    (h : ∀ x ∈ q.domain, g x ≠ 0) :
    Local q A (max m (n+1)) (f/g) := hf.binary hg fun _ a b => .div (Or.inl a) (Or.inl b) h

theorem Local.exp (hf : Local q A m f) :
    Local q A (max m 1) (fun x => Real.exp (f x)) := by
  intro S s hs hS hm
  obtain ⟨R,hr,he⟩ := hf S s hs hS (by omega)
  have e : GateOp q.domain R.fast (fun x => Real.exp (f x)) := .exp (Or.inl (by rw [he];simp))
  exact ⟨_,hr.snoc (.gate e (Set.insert_subset_insert (by rw [he];grind))
    ((hS.insert _).mono Subset.rfl (by omega))),rfl⟩

theorem Local.total {p : I → Scalar X} (U : Finset I)
    (hp : ∀ i ∈ U, Local q A m (p i)) :
    Local q A (m+1) (fun x => ∑ i ∈ U, p i x) := by
  induction U using Finset.induction_on with
  | empty =>
    simp
    exact (Local.literal 0).space (by omega)
  | @insert i U hi ih =>
    have h := (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj))).add
      (hp i (Finset.mem_insert_self _ _))
    simp only [max_self] at h
    simp only [Finset.sum_insert hi,add_comm (p i _)]
    exact h

theorem Local.sum [Fintype I] {p : I → Scalar X} (hp : ∀ i, Local q A m (p i)) :
    Local q A (m+1) (fun x => ∑ i, p i x) := .total _ fun i _ => hp i

end MatrixComplexity.Communication
