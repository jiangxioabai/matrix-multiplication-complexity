import MatrixComplexityLean.TrafficTriangle

/-! # Direct-sum tensor recovery with one scalar output per row -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {G : ℕ}

def aggregate (z : Data (Bank G s)) := ∑ g, ∑ i, triangle z g i

def dirX (j : Site G s s) : Data (Bank G s) := spike (.inl j)
def dirZ (j : Site G s s) : Data (Bank G s) := spike (.inr (.inl j))
def dirY (j : Site G s s) : Data (Bank G s) := spike (.inr (.inr j))

theorem aggregate_tensor :
    trio dirX dirZ dirY aggregate = bundle ℝ G s s s := by
  funext e
  rcases e with ⟨⟨a,i,j⟩,⟨b,j',k⟩,c,i',k'⟩
  simp [trio,aggregate,triangle,dirX,dirY,dirZ,Xc,Yc,Zc,spike,ite_and,ite_mul,mul_ite,bundle]
  <;> split_ifs <;> grind

/-- An explicit direct sum. All keys are shared between all query groups.
The baseline scores provide an invertible linear combination of the groups. -/
theorem independent_cover [NeZero n] (hm : 0 < M)
    (hq : G*(4*s) ≤ n) (hu : 1+s+s ≤ d) (h : ComputesIO (attention n d M) T) :
    ∃ p, p*M ≤ T+M ∧ Cover (4*M) (4*M) (4*M) (bundle ℝ G s s s) p := by
  obtain ⟨e⟩ := layouts hq hu
  obtain ⟨p,H,L,D,hp,hB,hf⟩ := certificate h (marked e) hm isOpen_univ (mem_univ _)
  have ha : aggregate ∈ D := by
    have he : aggregate = ∑ g, ∑ i, (fun z : Data (Bank G s) => triangle z g i) := by
      funext z; simp [Finset.sum_apply,aggregate]
    rw [he]
    exact D.sum_mem fun g _ => D.sum_mem fun i _ => third_att e g i (hf _)
  refine ⟨p,hp,?_⟩
  rw [← aggregate_tensor]
  exact hB.cubic dirX dirZ dirY ha

end MatrixComplexity.Communication
