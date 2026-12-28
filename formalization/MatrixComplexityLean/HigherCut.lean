import MatrixComplexityLean.HigherLayers

/-! # Two explicit orientations for the actual CP coefficients -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}

open DeltaRule DeltaRule.RectangularRankPowerProgram AsymptoticCosts
namespace Mixed
variable {j b l k r t : ℕ} {A B C Z O : Type}

def atBasis (x y z : Row n d) (w : Triple n) : Data (PVars n d) :=
  Sum.elim (basisInputs (toSample .q x (y,z))) (Pi.single w 1)

theorem basis_point (x y z : Row n d) (w : Triple n) :
    scalar (atBasis x y z w) = point x y z w := by
  unfold scalar atBasis
  simp only [Sum.elim_inl,Sum.elim_inr,coefficient,Pi.single_apply,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ w)]
  rfl

theorem two_cuts (W : Crossing m j l) (F : Triangles m d) (hn : n ≤ j*b) :
    Both n d (count n m l j b) (count m n l j b) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Row j b) by simpa using hn)
  let P (x : Row n d) i s p := relabel F.ip (fun l => (s,l)) (Pi.single x 1) (i,p)
  let Q (y : Row n d) h v p r := relabel e id
    (fun k => relabel F.pr (fun l => (k,l)) (Pi.single y 1) (p,r)) (h,v)
  let R (z : Row n d) i r t := relabel F.ir (fun l => (t,l)) (Pi.single z 1) (i,r)
  let S (w : Triple n) h v t s := relabel e (fun k => (s,k,t)) (Pi.single w 1) (h,v)
  apply crossed W P Q R S
  intro x y z w
  rw [← basis_point,F.restrict,split_correct e]
  rfl

theorem count_lower (hn : 0 < n) (hm : 0 < m) (hl : 0 < l) (h : n ≤ j*b) :
    n^3 ≤ count m n l j b := by
  have hj : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
  obtain ⟨D⟩ := rectRank_spec (l*m) (j*n) (b*n)
  apply le_trans _ (rectRank_pairs (by positivity) (by positivity) (by positivity) D).2.1
  nlinarith only [Nat.mul_le_mul_right (n*n) h]

end Mixed

end MatrixComplexity.TensorAttention
