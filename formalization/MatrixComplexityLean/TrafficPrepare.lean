import MatrixComplexityLean.TrafficPairing
import MatrixComplexityLean.TrafficScalar

/-! # Scans for the positive embedding and zero padding -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {q : Task X O} {A B : Set (Scalar X)} {f : Scalar X}

def Cheap (q : Task X O) (A : Set (Scalar X)) (k : ℕ) (f : Scalar X) :=
  ∃ B, B ⊆ A ∧ Small B k ∧ Local q B 4 f

theorem Cheap.const (a : ℝ) : Cheap q A k (fun _ => a) :=
  ⟨∅,empty_subset _,Small.empty _,(Local.literal a).space (by decide)⟩

theorem Cheap.job (h : Cheap q A k f) (hm : k+4 ≤ q.mem) : Job q A {f} (k+1) := by
  obtain ⟨B,hb,hs,hf⟩ := h
  exact (Job.batch hs hm (p:=fun _ : Unit => f) (fun _ => hf)).relax hb
    (singleton_subset_iff.mpr ⟨(),rfl⟩) (by simp)

theorem Cheap.family [Fintype I] {p : I → Scalar X} (hm : k+4 ≤ q.mem)
    (hp : ∀ i, Cheap q A k (p i)) : Job q A (range p) (Fintype.card I * (k+1)) := by
  apply (Job.family (fun i => (hp i).job hm)).relax Subset.rfl _ le_rfl
  rintro _ ⟨i,rfl⟩
  exact mem_iUnion.mpr ⟨i,rfl⟩

theorem Cheap.single (i : X) (h : Local q {coord i} 4 f) : Cheap q (range coord) 1 f :=
  ⟨_,singleton_subset_iff.mpr (mem_range_self _),⟨{coord i},by simp,by simp⟩,h⟩

theorem single_coord (i : X) : Local q {coord i} 0 (coord i) := .skip (mem_singleton _)

variable [NeZero n] (e : Pairing n r s d) (b : Bool)
  {Q : Task (Raw n r s) Z}

theorem entry_local (i : Fin n) (j : Fin r) :
    Local Q {coord (.inl (i,j))} 3 (fun x => posL b x i j) := by
  have h := single_coord (q:=Q) (.inl (i,j))
  have h' := (Local.literal 1).add (h.mul h)
  have h'' : Local Q {coord (.inl (i,j))} 1 (fun x => if b then x (.inl (i,j)) else 0) := by
    cases b
    · exact Local.literal _
    · exact h.space (by decide)
  exact (h'.add h'').space (by decide)

theorem cheap_query (i : Fin n) (k : Fin d) :
    Cheap Q (range coord) 1 (fun x => queryInput e (posL b x) i k) := by
  by_cases h : k ∈ range e.slot
  · obtain ⟨j|j,rfl⟩ := h <;> simp only [queryInput,fill_hit,Sum.elim_inl,Sum.elim_inr]
    · exact Cheap.single (.inl (i,j)) (((entry_local b i j).log
        (fun x _ => shift_positive b _)).space (by decide))
    · exact .const _
  · simp only [queryInput,fill_off _ _ h];exact .const _

theorem cheap_key (i : Fin n) (k : Fin d) :
    Cheap Q (range coord) 1 (fun x => arrangeAt e b x (kPort i k)) := by
  simp only [arrangeAt,arrange,kPort,Sum.elim_inl,Sum.elim_inr]
  by_cases h : i ∈ range e.key
  · obtain ⟨p,rfl⟩ := h
    simp only [fill_hit,keyInput]
    by_cases h : k ∈ range e.slot
    · obtain ⟨j|j,rfl⟩ := h <;> simp only [fill_hit,Sum.elim_inl,Sum.elim_inr]
      · exact .const _
      · exact Cheap.single (.inr (p.1,j)) (((Local.literal (sign p.2)).mul
          (single_coord _)).space (by decide))
    · simp only [fill_off _ _ h];exact .const _
  · simp only [fill_off _ _ h];exact .const _

theorem prepare (hm : 5 ≤ Q.mem) :
    Job Q (range coord) (inputSet (arrangeAt e b)) ((n*d+n*d+n)*2) := by
  have hh (i : Inputs n d) : Cheap Q (range coord) 1 (fun x => arrangeAt e b x i) := by
    rcases i with (⟨i,j⟩|⟨i,j⟩)|i
    · exact cheap_query e b i j
    · exact cheap_key e b i j
    · exact .const _
  apply (Cheap.family (p:=fun i x => arrangeAt e b x i) hm hh).relax Subset.rfl _ (by simp [Inputs,Rows])
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  exact ⟨i,rfl⟩

def rowSums (x : Data (Raw n r s)) (i : Fin n) := ∑ j, posL b x i j

theorem row_job (hm : 5 ≤ Q.mem) :
    Job Q (range coord) (ports (rowSums (s:=s) (r:=r) b)) (n*r*2 + n*r*3) := by
  let f := fun (x : Data (Raw n r s)) (p : Rows n r) => posL b x p.1 p.2
  have ha : Job Q (range coord) (ports f) (n*r*2) := by
    have he := Cheap.family (q:=Q) (p:=fun p x => f x p) (k:=1) hm
      (fun p => Cheap.single _ ((entry_local b p.1 p.2).space (by decide)))
    simpa [Rows,ports] using he
  have h := (df_total (fun (i : Fin n) (j : Fin r) => (i,j))).asEAC univ
  simp only [Fintype.card_fin] at h
  exact ha.seq ((spill_circuit (q:=Q) (by unfold AdmissibleMemory; omega) f h).relax
    subset_union_right Subset.rfl le_rfl)

theorem pair_cheap {q : Task X O} {A : Set (Scalar X)} {f g t : Scalar X}
    (hf : f ∈ A) (hg : g ∈ A) (h : Local q {f,g} 4 t) : Cheap q A 2 t :=
  ⟨_,insert_subset hf (singleton_subset_iff.mpr hg),
    (show Small ({g} : Set (Scalar X)) 1 from ⟨{g},by simp,by simp⟩).insert f,h⟩

theorem last_entry (M : ℕ) (g : Data (Raw n r s) → Data (Inputs n d))
    (hg : ∀ z i, g z i = partials (attention n d M) (arrangeAt e b z) i)
    (i : Fin n) (k : Fin s) :
    Cheap Q (ports (rowSums b) ∪ ports g) 2 (fun x => projected b x i k) := by
  let f := fun x : Data (Raw n r s) => rowSums b x i
  let u := fun x => g x (chosen e i k)
  have hi : (fun x : Data (Raw n r s) => projected b x i k) =
      (((fun _ => (2:ℝ))*f + (fun _ => (n:ℝ)) - (fun _ => 2*(r:ℝ))) / (fun _ => 2))*u := by
    funext x
    dsimp only [f,u,Pi.div_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
    rw [hg]
    exact (paired_gradient e (P:=posL b x) (fun _ _ => shift_positive _ _)
      (keyMatrix x) i k M).symm
  rw [hi]
  apply pair_cheap (f:=f) (g:=u) (Or.inl ⟨i,rfl⟩) (Or.inr ⟨chosen e i k,rfl⟩)
  have hf : Local Q {f,u} 0 f := Local.skip (Or.inl rfl)
  have hu : Local Q {f,u} 0 u := Local.skip (Or.inr rfl)
  exact ((((((Local.literal 2).mul hf).add (Local.literal _)).sub (Local.literal _)).div
    (Local.literal _) (fun _ _ => by norm_num)).mul hu).space (by decide)

end MatrixComplexity.Communication
