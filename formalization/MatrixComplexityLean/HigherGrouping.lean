import MatrixComplexityLean.HigherNumerical

/-! # The three grouped ranks are exactly the rectangular matrix-product rank -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open DeltaRule DeltaRule.RectangularRankPowerProgram AsymptoticCosts
variable {r : ℕ} {α : ℝ}

inductive Socket | q | k | r deriving DecidableEq
open Socket

abbrev Sample (n d : ℕ) := Socket → Row n d
abbrev Double (n d : ℕ) := Row n d × Row n d

def toSample (s : Socket) (x : Row n d) (y : Double n d) : Sample n d :=
  match s with
  | .q => fun | .q => x | .k => y.1 | .r => y.2
  | .k => fun | .k => x | .r => y.1 | .q => y.2
  | .r => fun | .r => x | .q => y.1 | .k => y.2

def orient (s : Socket) (z : Triple n) : Triple n := match s with
  | .q => z
  | .k => (z.2.2,z.1,z.2.1)
  | .r => (z.2.1,z.2.2,z.1)

def point (x y z : Row n d) (p : Triple n) : ℝ :=
  if x.1 = p.1 ∧ (y.1,z.1) = p.2 ∧ x.2 = y.2 ∧ y.2 = z.2 then 1 else 0

def tensor (x : Sample n d) := point (x q) (x k) (x .r)

def basisInputs (x : Sample n d) : Data (Tables n d) :=
  Sum.elim (Pi.single (x q) 1) (Sum.elim (Pi.single (x k) 1) (Pi.single (x .r) 1))

theorem coefficient (x : Sample n d) : cp (basisInputs x) = tensor x := by
  funext p
  unfold cp
  rw [Finset.sum_eq_single (x q).2]
  · simp [basisInputs,tensor,point,Pi.single_apply,Prod.ext_iff]
    <;> split_ifs <;> first | norm_num | grind
    all_goals grind
  · intro u _ hu
    simp [basisInputs,Pi.single_apply,Prod.ext_iff,hu]
  · simp

def grouped (s : Socket) (x : Row n d) (y : Double n d) (z : Triple n) :=
  tensor (toSample s x y) (orient s z)

theorem grouped_eq (s : Socket) (x : Row n d) (y : Double n d) (z : Triple n) :
    grouped s x y z = point x y.1 y.2 z := by
  cases s <;> simp [grouped,tensor,toSample,orient,point,Prod.ext_iff] <;> grind

def flatten (n : ℕ) : Pair n ≃ Fin (n*n) := Fintype.equivFinOfCardEq (by simp)

def splitRight (v : Row d (n*n)) : Double n d :=
  ((((flatten n).symm v.2).1,v.1),(((flatten n).symm v.2).2,v.1))
def splitOut (z : Row n (n*n)) : Triple n := (z.1,(flatten n).symm z.2)

theorem point_restrict (x : Row n d) (v : Row d (n*n)) (z : Row n (n*n)) :
    point x (splitRight v).1 (splitRight v).2 (splitOut z) = rectangularCoefficients x v z := by
  simp [point,splitOut,splitRight,rectangularCoefficients,and_comm,and_left_comm]

def groupRank (s : Socket) (n d : ℕ) := sInf {l | Nonempty
  (CoefficientDecomposition (grouped (n:=n) (d:=d) s) (Fin l))}

theorem grouping_upper (s : Socket) (n d : ℕ) :
    Nonempty (CoefficientDecomposition (grouped (n:=n) (d:=d) s) (Fin (rectRank n d (n*n)))) := by
  obtain ⟨D⟩ := rectRank_spec n d (n*n)
  refine ⟨D.left,fun t y => if y.1.2=y.2.2 then D.right t (y.1.2,flatten n (y.1.1,y.2.1)) else 0,
    fun t z => D.output t (z.1,flatten n z.2),?_⟩
  intro x y z
  rw [grouped_eq]
  by_cases he : y.1.2=y.2.2
  · simp only [he,if_true]
    rw [← D.computes]
    simp [point,rectangularCoefficients,he,and_comm,and_left_comm]
  · simp [point,he]

theorem grouping_lower (s : Socket)
    (D : CoefficientDecomposition (grouped (n:=n) (d:=d) s) (Fin r)) :
    rectRank n d (n*n) ≤ r := by
  refine rectRank_le ⟨D.left,fun t v => D.right t (splitRight v),
    fun t z => D.output t (splitOut z),?_⟩
  intro x y z
  rw [← point_restrict,← grouped_eq s x (splitRight y),D.computes]

theorem proposition_5_2_grouped (s : Socket) (n d : ℕ) :
    groupRank s n d = rectRank n d (n*n) := by
  let S := {l | Nonempty (CoefficientDecomposition (grouped (n:=n) (d:=d) s) (Fin l))}
  have h : rectRank n d (n*n) ∈ S := grouping_upper _ _ _
  exact le_antisymm (csInf_le (OrderBot.bddBelow _) h)
    (le_csInf (show S.Nonempty from ⟨_,h⟩) (fun _ h' => grouping_lower _ h'.some))

theorem side_two (n : ℕ) : side 2 n = n*n := by
  rw [side,show (2:ℝ) = (↑(2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  simp [sq,← Nat.cast_mul]

theorem grouped_growth (s : Socket) (ha : 0 ≤ α) :
    PowerGrowth (fun n => (groupRank s n (side α n):ℝ)) (gamma α) := by
  have h := weighted_growth zero_le_one ha (show (0:ℝ) ≤ 2 by norm_num)
  rw [show weightedRank 1 α 2 = (fun n => (rectRank n (side α n) (n*n):ℝ)) by
    funext n; simp [weightedRank,side_two]] at h
  simp only [proposition_5_2_grouped,gamma]
  exact h

end MatrixComplexity.TensorAttention
