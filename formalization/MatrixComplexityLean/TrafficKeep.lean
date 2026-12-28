import MatrixComplexityLean.TrafficLoad

/-! # Keeping temporary buffers across gate sequences -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {q : Task X O} {S R W : State X O}

variable {A B C D E : Set (Scalar X)} {f g u : Scalar X}

def Keep (q : Task X O) (A : Set (Scalar X)) (m : ℕ) (B : Set (Scalar X)) :=
  ∀ (S : State X O) (s : ℕ), A ⊆ S.fast → Small S.fast s → s+m ≤ q.mem →
    ∃ R, Run q S R 0 ∧ R.fast = S.fast ∪ B

theorem Keep.thin (h : Keep q A m B) (he : C ⊆ B) : Keep q A m C := by
  intro S s ha hs hm
  obtain ⟨R,hr,hh⟩ := h _ _ ha hs hm
  exact ⟨_,hr.snoc (.drop (show S.fast ∪ C ⊆ R.fast by rw [hh];exact union_subset_union Subset.rfl he)),rfl⟩

theorem Keep.localOne (h : Keep q A m B) (hf : f ∈ B) : Local q A m f := by
  intro S s ha hs hm
  obtain ⟨R,hr,hh⟩ := h _ _ ha hs hm
  exact ⟨_,hr.snoc (.drop (show insert f S.fast ⊆ R.fast by rw [hh];grind)),rfl⟩

theorem Local.keep (h : Local q A m f) : Keep q A m {f} := by
  intro S s ha hs hm
  obtain ⟨R,hr,hh⟩ := h _ _ ha hs hm
  exact ⟨R,hr,by rw [hh,union_comm,singleton_union]⟩

theorem Keep.step (h : Keep q A m B) (hb : Small B n) (he : n+k ≤ m)
    (hf : Local q B k f) : Keep q A m (insert f B) := by
  intro S s ha hs hm
  obtain ⟨R,hr,hh⟩ := h _ _ ha hs hm
  obtain ⟨W,hw,hf'⟩ := hf R (s+n) (by rw [hh];exact subset_union_right)
    (by rw [hh];exact hs.union hb) (by omega)
  exact ⟨_,hr.trans hw,by rw [hf',hh];grind⟩

theorem Local.pre (h : Local q B m f) (he : B ⊆ A) : Local q A m f :=
  fun S s ha => h _ _ (he.trans ha)

theorem Keep.known (h : B ⊆ A) : Keep q A m B := by
  intro S s ha hs hm
  exact ⟨S,.nil,(union_eq_self_of_subset_right (h.trans ha)).symm⟩

theorem Local.log (hf : Local q A m f) (h : ∀ x ∈ q.domain, 0 < f x) :
    Local q A (max m 1) (fun x => Real.log (f x)) := by
  intro S s hs hS hm
  obtain ⟨R,hr,he⟩ := hf S s hs hS (by omega)
  have e : GateOp q.domain R.fast (fun x => Real.log (f x)) := .log (Or.inl (by rw [he];simp)) h
  exact ⟨_,hr.snoc (.gate e (Set.insert_subset_insert (by rw [he];grind))
    ((hS.insert _).mono Subset.rfl (by omega))),rfl⟩

theorem Small.finset (h : Small A n) : ∃ U : Finset (Scalar X), ↑U = A ∧ U.card ≤ n := by
  obtain ⟨D,hD,h⟩ := h
  exact ⟨D.filter (· ∈ A),Set.ext fun f => ⟨fun h => (Finset.mem_filter.mp h).2,fun hv =>
    Finset.mem_filter.mpr ⟨hD hv,hv⟩⟩,(Finset.card_filter_le _ _).trans h⟩

theorem Job.stage {B : Set (Scalar Y)} {p : Scalar Y → Scalar X} (ht : Small A s)
    (hm : s+m ≤ q.mem) (hb : Small B t) (h : ∀ f ∈ B, Local q A m (p f)) :
    Job q A (p '' B) (s+t) := by
  obtain ⟨U,hu,hU⟩ := hb.finset
  apply (Job.batch ht hm (p:=fun i : U => p i.val) (fun i => h _ (hu ▸ i.property))).relax
    Subset.rfl _ (Nat.add_le_add (le_refl s) (by simpa using hU))
  rintro f ⟨i,hi,rfl⟩
  exact ⟨⟨i,show i ∈ (↑U : Set _) from hu.symm ▸ hi⟩,rfl⟩

end MatrixComplexity.Communication
