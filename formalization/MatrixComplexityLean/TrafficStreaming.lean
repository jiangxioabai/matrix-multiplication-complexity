import MatrixComplexityLean.TrafficCosts

/-! # Streaming pairs of chunks with no slow score table -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

open AttentionPrecision (att mean value)
variable [NeZero n] (e : Fin n ↪ Rows b h)

abbrev Slice (e : Fin n ↪ Rows b h) (p : Fin b) := {i // (e i).1 = p}

theorem slice_size (p : Fin b) : Fintype.card (Slice e p) ≤ h := by
  have hi : Function.Injective (fun i : Slice e p => (e i).2) := by
    intro i j he
    exact Subtype.ext (e.injective (Prod.ext (i.property.trans j.property.symm) he))
  simpa using Fintype.card_le_of_injective _ hi

abbrev Partial (n b : ℕ) := (Fin n ⊕ Fin n) × Fin b

def parts (x : Data (Inputs n d)) (k : Partial n b) :=
  Sum.elim (fun i => ∑ j : Slice e k.2, Real.exp (score x i j) * x (vPort j))
    (fun i => ∑ j : Slice e k.2, Real.exp (score x i j)) k.1

def localParts (p r : Fin b) (k : Slice e p ⊕ Slice e p) : Scalar (Inputs n d) :=
  fun x => parts e x (Sum.map Subtype.val Subtype.val k,r)

def chunkInputs (d : ℕ) (p r : Fin b) : Set (Scalar (Inputs n d)) :=
  range (fun i : Slice e p × Fin d => coord (qPort i.1 i.2)) ∪
  range (fun i : Slice e r × Fin d => coord (kPort i.1 i.2)) ∪
  range (fun i : Slice e r => coord (vPort i))

theorem chunk_bound (p r : Fin b) : Small (chunkInputs e d p r) (h*d+h*d+h) := by
  apply ((Small.range _).union (Small.range _)).union (Small.range _) |>.mono Subset.rfl
  simp only [Fintype.card_prod,Fintype.card_fin]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (slice_size e p))
    (Nat.mul_le_mul_right _ (slice_size e r))) (slice_size e r)

theorem chunk_subset (p r : Fin b) : chunkInputs e d p r ⊆ range coord := by
  rintro _ ((⟨i,rfl⟩|⟨j,rfl⟩)|⟨k,rfl⟩) <;> exact mem_range_self _

theorem weight_local {p r : Fin b} (i : Slice e p) (j : Slice e r) :
    Local (attention n d M) (chunkInputs e d p r) 2
      (fun x => Real.exp (score x i j)) := by
  have ha (u : Fin d) : Local (attention n d M) (chunkInputs e d p r) 0 (coord (qPort i u)) :=
    Local.skip (Or.inl (Or.inl ⟨(i,u),rfl⟩))
  have hb (u : Fin d) : Local (attention n d M) (chunkInputs e d p r) 0 (coord (kPort j u)) :=
    Local.skip (Or.inl (Or.inr ⟨(j,u),rfl⟩))
  exact (Local.sum (q:=attention n d M) (A:=chunkInputs e d p r) (m:=1)
    (p:=fun u : Fin d => coord (qPort i.val u) * coord (kPort j.val u)) fun u =>
    (ha u).mul (hb u)).exp

theorem chunk (p r : Fin b) (hd : 1 ≤ d) (hm : 6*h*d+4 ≤ M) :
    Job (attention n d M) (range coord) (range (localParts e p r)) (6*h*d) := by
  have ht : h ≤ h*d := by nlinarith
  have he (k : Slice e p ⊕ Slice e p) :
      Local (attention n d M) (chunkInputs e d p r) 3 (localParts e p r k) := by
    cases k with
    | inl i =>
      refine Local.sum (q:=attention n d M) (A:=chunkInputs e d p r) (m:=2)
        (p:=fun j : Slice e r => (fun x => Real.exp (score x i.val j.val)) * coord (vPort j.val)) ?_
      exact fun j => (weight_local e i j).mul (Local.skip (Or.inr ⟨j,rfl⟩))
    | inr i =>
      exact Local.sum (q:=attention n d M) (A:=chunkInputs e d p r) (m:=2)
        (p:=fun j : Slice e r => fun x => Real.exp (score x i.val j.val)) fun j =>
        weight_local e i j
  apply (Job.batch (chunk_bound e p r) (m:=3) (by change _ ≤ M;linarith) he).relax
    (chunk_subset e p r) Subset.rfl
  rw [Fintype.card_sum]
  linarith [slice_size e p]

theorem all_parts (hd : 1 ≤ d) (hm : 6*h*d+4 ≤ M) :
    Job (attention n d M) (range coord) (ports (parts e)) (b*(b*(6*h*d))) := by
  have hs := Job.family fun p => Job.family fun r => chunk e p r hd hm
  rw [Fintype.card_fin] at hs
  apply hs.relax Subset.rfl _ le_rfl
  rintro f ⟨⟨i|i,r⟩,rfl⟩
  · exact mem_iUnion.mpr ⟨(e i).1,mem_iUnion.mpr ⟨r,.inl ⟨i,rfl⟩,rfl⟩⟩
  · exact mem_iUnion.mpr ⟨(e i).1,mem_iUnion.mpr ⟨r,.inr ⟨i,rfl⟩,rfl⟩⟩

def sums (x : Data (Inputs n d)) (i : Fin n ⊕ Fin n) :=
  Sum.elim (num x) (den x) i

theorem sum_parts (x : Data (Inputs n d)) (i : Fin n ⊕ Fin n) :
    (∑ p : Fin b, parts e x (i,p)) = sums x i := by
  cases i with
  | inl i =>
    exact Fintype.sum_fiberwise (fun p => (e p).1) (fun j => Real.exp (score x i j) * x (vPort j))
  | inr i =>
    exact Fintype.sum_fiberwise (fun p => (e p).1) (fun j => Real.exp (score x i j))

theorem total_job (hm : AdmissibleMemory M) :
    Job (attention n d M) (ports (parts e)) (ports sums) ((n+n)*b*3) := by
  have he := (df_total (fun (i : Fin n ⊕ Fin n) (k : Fin b) => (i,k))).asEAC univ
  simp only [Fintype.card_sum,Fintype.card_fin] at he
  apply (spill_circuit hm (parts e) he).relax Subset.rfl _ le_rfl
  rintro f ⟨i,rfl⟩
  exact ⟨i,funext fun x => sum_parts e x i⟩

theorem divide_job (hm : AdmissibleMemory M) :
    Job (attention n d M) (ports sums) (ports att) (n*3) := by
  have h (i : Fin n) : Job (attention n d M) (ports sums) {fun x => att x i} 3 :=
    Job.pair (f:=fun x => num x i) (g:=fun x => den x i)
      ⟨.inl i,rfl⟩ ⟨.inr i,rfl⟩ hm (.div (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl))
        (fun x _ => (positive x i).ne'))
  have hi := Job.family h
  rw [Fintype.card_fin] at hi
  apply hi.relax Subset.rfl _ le_rfl
  rintro f ⟨i,rfl⟩
  exact mem_iUnion.mpr ⟨i,rfl⟩

def streamCost (n d b h : ℕ) := b*(b*(6*h*d)) + (n+n)*b*3 + n*3 + n*2

theorem stream_bound (hn : n ≤ b*h) (hd : 1 ≤ d) (hm : 6*h*d+4 ≤ M) :
    ComputesIO (attention n d M) (streamCost n d b h) := by
  have mh : AdmissibleMemory M := by unfold AdmissibleMemory;omega
  obtain ⟨a⟩ := packing hn
  have h := (all_parts a hd hm).seq ((total_job a mh).relax subset_union_right Subset.rfl le_rfl)
  have h' := h.seq ((divide_job mh).relax subset_union_right Subset.rfl le_rfl)
  simpa only [Fintype.card_fin,streamCost] using Job.finish (q:=attention n d M)
    (show 0 < M by omega) h'

end MatrixComplexity.Communication
