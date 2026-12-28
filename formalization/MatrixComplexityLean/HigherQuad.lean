import MatrixComplexityLean.HigherGrouping
import MatrixComplexityLean.TopBini

/-! # Ordinary and Euclidean border four-mode rank over the reals -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open DeltaRule AsymptoticCosts
variable {r h : ℕ} {a b : ℝ}


abbrev Quad (I J K L : Type) := I × J × K × L → ℝ

def QuadAtMost {I J K L : Type} (T : Quad I J K L) (r : ℕ) :=
  ∃ (A : Fin r → I → ℝ) (B : Fin r → J → ℝ)
    (C : Fin r → K → ℝ) (D : Fin r → L → ℝ),
    ∀ i j k l, T (i,j,k,l) = ∑ t, A t i * B t j * C t k * D t l

def quadRank {I J K L : Type} (T : Quad I J K L) := sInf {r | QuadAtMost T r}

def Border4 {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (T : Quad I J K L) (r : ℕ) := T ∈ closure {W | QuadAtMost W r}

def quadBorder {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (T : Quad I J K L) := sInf {r | Border4 T r}

section

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem quad_spec (T : Quad I J K L) : QuadAtMost T (quadRank T) := by
  classical
  apply csInf_mem (s:={r | QuadAtMost T r})
  let e := Fintype.equivFin (I × J × K)
  refine ⟨Fintype.card (I × J × K),fun u i => if (e.symm u).1=i then 1 else 0,
    fun u j => if (e.symm u).2.1=j then 1 else 0,
    fun u k => if (e.symm u).2.2=k then 1 else 0,
    fun u l => T ((e.symm u).1,(e.symm u).2.1,(e.symm u).2.2,l),?_⟩
  intro i j k l
  rw [← Equiv.sum_comp e]
  simp [Fintype.sum_prod_type,ite_mul]

theorem quad_le {T : Quad I J K L} (h : QuadAtMost T r) : quadRank T ≤ r :=
  csInf_le (s:={r | QuadAtMost T r}) (OrderBot.bddBelow _) h

theorem border4_le (T : Quad I J K L) : quadBorder T ≤ quadRank T :=
  csInf_le (s:={r | Border4 T r}) (OrderBot.bddBelow _)
    (subset_closure (show T ∈ {W | QuadAtMost W (quadRank T)} from quad_spec T))

theorem border4_spec (T : Quad I J K L) : Border4 T (quadBorder T) :=
  csInf_mem (s:={r | Border4 T r}) ⟨quadRank T,subset_closure (quad_spec T)⟩

end

abbrev Format (n d : ℕ) := Quad (Row n d) (Row n d) (Row n d) (Triple n)
def core (n d : ℕ) : Format n d := fun z => point z.1 z.2.1 z.2.2.1 z.2.2.2

open BatchedTop1

def project4 (T : Format n d) (y : Entries 1 n d × Entries 1 d (n*n) × Entries 1 n (n*n)) :=
  T (y.1.2,(splitRight y.2.1.2).1,(splitRight y.2.1.2).2,splitOut y.2.2.2)

theorem project4_correct (n d : ℕ) :
    project4 (core n d) = products 1 n d (n*n) := by
  funext y
  rw [project4,core,point_restrict,products,independentCopies,if_pos]
  exact ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩

theorem project4_rank {T : Format n d} (h : QuadAtMost T r) :
    CoefficientRankAtMost (project4 T) r := by
  obtain ⟨A,B,C,D,h⟩ := h
  refine ⟨Fin r,Finset.univ,fun t x => A t x.2,
    fun t y => B t (splitRight y.2).1 * C t (splitRight y.2).2,
    fun t z => D t (splitOut z.2),by simp,?_⟩
  intro y
  rw [project4,h]
  simp only [mul_assoc]

theorem project4_border (n d : ℕ) : Border (products 1 n d (n*n)) (quadBorder (core n d)) := by
  rw [← project4_correct]
  have hc : Continuous (project4 (n:=n) (d:=d)) :=
    continuous_pi fun _ => continuous_apply _
  let r := quadBorder (core n d)
  have hh : MapsTo (project4 (n:=n) (d:=d)) {T | QuadAtMost T r}
      {W | CoefficientRankAtMost W r} := fun _ h => project4_rank h
  exact hh.closure hc (border4_spec (core n d))

theorem four_lower (ha : 0 ≤ a) (hn : 1 < n) :
    (n:ℝ)^gamma a ≤ quadBorder (core n (side a n)) := by
  exact border_finite zero_le_one ha (by norm_num : (0:ℝ) ≤ 2) hn (project4_border n (side a n))
    (by simp) (side_ge _ _) (by simpa [side_two] using side_ge 2 n)

end MatrixComplexity.TensorAttention
