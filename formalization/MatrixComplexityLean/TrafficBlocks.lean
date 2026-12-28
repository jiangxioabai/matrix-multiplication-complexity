import MatrixComplexityLean.TrafficScalar

/-! # Substituting square blocks into an arbitrary bilinear computation -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

abbrev Cell (h : ℕ) := Rows h h
abbrev BundleIndex (h : ℕ) := Cell h ⊕ Cell h ⊕ Cell h
abbrev Packet (X : Type) (h : ℕ) := Data X → Jet (Cell h) (Cell h)

def leftLane (f : Packet X h) (i : Cell h) : Scalar X := fun x => (f x).left i
def rightLane (f : Packet X h) (i : Cell h) : Scalar X := fun x => (f x).right i
def mixedLane (f : Packet X h) (i : Cell h) : Scalar X :=
  fun x => ∑ j, (f x).mixed (i.1,j) (j,i.2)

def lane (f : Packet X h) : BundleIndex h → Scalar X :=
  Sum.elim (leftLane f) (Sum.elim (rightLane f) (mixedLane f))

def block (f : Packet X h) : Set (Scalar X) := range (lane f)

theorem index_size (h : ℕ) : Fintype.card (BundleIndex h) = 3*h*h := by
  simp [BundleIndex,Cell,Rows];ring

def blockMemory (h : ℕ) := 6*h*h+4
def blockTransfers (h : ℕ) := 9*h*h

variable {f g : Packet X h} {q : Task X O} {A : Set (Scalar X)}

theorem many_cells (f : Packet X h) : Small (block f) (3*h*h) := by
  rw [← index_size];exact Small.range _

theorem left_local (he : block f ⊆ A) (i : Cell h) : Local q A 0 (leftLane f i) :=
  Local.skip (he ⟨.inl i,rfl⟩)
theorem right_local (he : block f ⊆ A) (i : Cell h) : Local q A 0 (rightLane f i) :=
  Local.skip (he ⟨.inr (.inl i),rfl⟩)
theorem mixed_local (he : block f ⊆ A) (i : Cell h) : Local q A 0 (mixedLane f i) :=
  Local.skip (he ⟨.inr (.inr i),rfl⟩)

theorem lane_job (R : Packet X h) (hm : blockMemory h ≤ q.mem)
    (he : ∀ i, Local q (block f ∪ block g) 4 (lane R i)) :
    Job q (block f ∪ block g) (block R) (blockTransfers h) := by
  unfold blockMemory at hm
  apply (Job.batch ((many_cells f).union (many_cells g)) (by linarith) he).relax
    Subset.rfl Subset.rfl
  rw [index_size,blockTransfers]
  exact le_of_eq (by ring)

theorem add_job (f g : Packet X h) (hm : blockMemory h ≤ q.mem) :
    Job q (block f ∪ block g) (block fun x => Jet.add (f x) (g x)) (blockTransfers h) := by
  apply lane_job _ hm
  rintro (i|i|i)
  · exact ((left_local subset_union_left i).add (left_local subset_union_right i)).space (by decide)
  · exact ((right_local subset_union_left i).add (right_local subset_union_right i)).space (by decide)
  · have hh : lane (fun x => Jet.add (f x) (g x)) (.inr (.inr i)) =
        mixedLane f i + mixedLane g i := by
      funext x;simp [lane,Jet.add,mixedLane,Finset.sum_add_distrib]
    rw [hh]
    exact ((mixed_local subset_union_left i).add (mixed_local subset_union_right i)).space (by decide)

theorem sub_job (f g : Packet X h) (hm : blockMemory h ≤ q.mem) :
    Job q (block f ∪ block g) (block fun x => Jet.sub (f x) (g x)) (blockTransfers h) := by
  apply lane_job _ hm
  rintro (i|i|i)
  · exact ((left_local subset_union_left i).sub (left_local subset_union_right i)).space (by decide)
  · exact ((right_local subset_union_left i).sub (right_local subset_union_right i)).space (by decide)
  · have hh : lane (fun x => Jet.sub (f x) (g x)) (.inr (.inr i)) =
        mixedLane f i - mixedLane g i := by
      funext x;simp [lane,Jet.sub,mixedLane,Finset.sum_sub_distrib]
    rw [hh]
    exact ((mixed_local subset_union_left i).sub (mixed_local subset_union_right i)).space (by decide)

theorem mixed_mul (f g : Packet X h) (i : Cell h) :
    mixedLane (fun x => Jet.binary Binary.mul (f x) (g x)) i =
      (fun x => (g x).value) * mixedLane f i + (fun x => (f x).value) * mixedLane g i +
      (fun x => ∑ j, leftLane f (i.1,j) x * rightLane g (j,i.2) x) +
      (fun x => ∑ j, leftLane g (i.1,j) x * rightLane f (j,i.2) x) := by
  funext x
  simp [mixedLane,Jet.binary,Binary.mul,Jet.binaryRowLeft,Jet.binaryRowRight,
    AnalyticRank.product,leftLane,rightLane,Finset.sum_add_distrib,Finset.mul_sum,add_assoc]

def FixedValue (f : Packet X h) := ∃ c, ∀ x, (f x).value = c

theorem mul_job (hf : FixedValue f) (hg : FixedValue g) (hm : blockMemory h ≤ q.mem) :
    Job q (block f ∪ block g) (block fun x => Jet.binary Binary.mul (f x) (g x))
      (blockTransfers h) := by
  apply lane_job _ hm
  have ha : block f ⊆ block f ∪ block g := subset_union_left
  have hb : block g ⊆ block f ∪ block g := subset_union_right
  have h1 : Local q (block f ∪ block g) 1 (fun x => (f x).value) := by
    obtain ⟨c,hc⟩ := hf
    exact .atom (Or.inr ⟨c,funext hc⟩)
  have h2 : Local q (block f ∪ block g) 1 (fun x => (g x).value) := by
    obtain ⟨c,hc⟩ := hg
    exact .atom (Or.inr ⟨c,funext hc⟩)
  rintro (i|i|i)
  · exact ((h2.mul (left_local ha i)).add (h1.mul (left_local hb i))).space (by decide)
  · exact ((h2.mul (right_local ha i)).add (h1.mul (right_local hb i))).space (by decide)
  · simp only [lane,Sum.elim_inr,mixed_mul]
    have hh := (h2.mul (mixed_local ha i)).add (h1.mul (mixed_local hb i))
    exact ((hh.add (Local.sum (p:=fun j => leftLane f (i.1,j) * rightLane g (j,i.2))
      fun j => (left_local ha _).mul (right_local hb _))).add
      (Local.sum (p:=fun j => leftLane g (i.1,j) * rightLane f (j,i.2)) fun j =>
        (left_local hb _).mul (right_local ha _))).space (by decide)

end MatrixComplexity.Communication
