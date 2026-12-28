import MatrixComplexityLean.TrafficPull

/-! # Checkpoint traffic and the backward pass for one phase -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {A B : Finset (Scalar X)} {D : Scalar X → Scalar X → Scalar Y}
  {Q : Task Y Z} {ρ : Data Y → Data X} {P : Set (Scalar Y)}

def replaySet (ρ : Data Y → Data X) (L : Test X Y) (A B : Finset (Scalar X)) :=
  seeded ρ A ∪ (testAt L '' (↑A ∪ ↑B))


theorem weight_local_job (L : Test X Y)
    (hr : ∀ i, Keep Q (seeded ρ A) (M+M+5) (stock ρ B D i))
    (hb : Small (↑B : Set (Scalar X)) M)
    (i : Scalar X) (hi : i ∈ A) :
    Local Q (replaySet ρ L A B) (M+M+5) (testAt (back (sweep A B D) L) i) := by
  let R := replaySet ρ L A B ∪ stock ρ B D i
  have ha (f : Scalar X) (hf : f ∈ B) : Local Q R 0 (D f i) :=
    Local.skip (Or.inr (Or.inr ⟨f,hf,rfl⟩))
  have ht (f : Scalar X) (hf : f ∈ B) : Local Q R 0 (testAt L f) :=
    Local.skip (Or.inl (Or.inr ⟨f,Or.inr hf,rfl⟩))
  have hs := Local.total (p:=fun f => D f i * testAt L f) B fun f hf => (ha f hf).mul (ht f hf)
  have hv : Local Q R 1 (if i ∈ B then 0 else testAt L i) := by
    split
    · exact Local.literal _
    · exact Local.atom (Or.inl (Or.inl (Or.inr ⟨i,Or.inl hi,rfl⟩)))
  rw [pull_weights,if_pos hi]
  exact ((hr i).after (stock_size ρ D i hb) subset_union_left (hv.add hs)).space (by omega)

theorem save_job (hr : ∀ i, Keep Q (seeded ρ A) (M+M+5) (stock ρ B D i))
    (ha : Small (↑A : Set (Scalar X)) M) (hb : Small (↑B : Set (Scalar X)) M)
    (hm : 5*M+7 ≤ Q.mem) :
    Job Q (baseVal ρ '' A) (baseVal ρ '' B) (4*M+2) := by
  intro S hs
  obtain ⟨R,t,ht,he,hu⟩ := Job.stage (p:=baseVal ρ) (buffer_size ρ ha)
    (m:=M+M+5) (by omega) hb
    (fun f hf => (hr 0).localOne (Or.inl ⟨_,hf,rfl⟩)) S (seeded_ready hs)
  exact ⟨R,t,by omega,he,hu⟩

theorem pull_job (hr : ∀ i, Keep Q (seeded ρ A) (M+M+5) (stock ρ B D i))
    (ha : Small (↑A : Set (Scalar X)) M) (hb : Small (↑B : Set (Scalar X)) M)
    (hm : 5*M+7 ≤ Q.mem) (L : Test X Y) :
    Job Q ((baseVal ρ '' A) ∪ range (testAt L)) (range (testAt (back (sweep A B D) L))) (4*M+2) := by
  have hs : Small (replaySet ρ L A B) (M+2+(M+M)) :=
    (buffer_size ρ ha).union ((ha.union hb).image _)
  intro S hi
  have he : Ready S (replaySet ρ L A B) :=
    (seeded_ready (hi.lower subset_union_left)).union
      (hi.lower ((image_subset_range _ _).trans subset_union_right))
  obtain ⟨R,t,ht,hv,hu⟩ := Job.stage hs (m:=M+M+5) (by omega) ha
    (weight_local_job L hr hb) S he
  refine ⟨R,t,by omega,hv,?_⟩
  rintro _ ⟨i,rfl⟩
  by_cases e : i ∈ A
  · exact hu _ ⟨i,e,rfl⟩
  rw [pull_weights,if_neg e,add_zero]
  split
  · exact Or.inr ⟨0,rfl⟩
  · exact (hi.extend hv) _ (Or.inr (mem_range_self i))

end MatrixComplexity.Communication
