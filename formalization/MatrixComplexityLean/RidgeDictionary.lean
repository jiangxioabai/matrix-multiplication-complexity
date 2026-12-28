import MatrixComplexityLean.GateStationarity
import MatrixComplexityLean.AlgebraicBorderRank
import MatrixComplexityLean.CircuitWork

/-! # A simultaneous dictionary for the three mixed faces and the cubic part -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K]


structure Slope (I J L K : Type) where
  a : I → K
  b : J → K
  c : L → K

abbrev Slot (I J L K : Type) := Slope I J L K × Slope I J L K
abbrev Bank (I J L K : Type) := Finset (Slot I J L K)
abbrev Cube (I J L K : Type) := I × J × L → K

namespace Bank

variable {S R : Bank I J L K}

def piece (p : Slot I J L K) (h : Slope I J L K) : Cube I J L K :=
  fun ⟨i,j,l⟩ => p.1.a i*p.2.b j*h.c l + p.1.a i*h.b j*p.2.c l + h.a i*p.1.b j*p.2.c l

def space (S : Bank I J L K) : Submodule K (Cube I J L K) where
  carrier := {f | ∃ h : Slot I J L K → Slope I J L K, f = ∑ p ∈ S, piece p (h p)}
  zero_mem' := by
    refine ⟨fun _ => ⟨0,0,0⟩,?_⟩
    funext e
    simp [Finset.sum_apply,piece]
  add_mem' := by
    rintro f g ⟨h,rfl⟩ ⟨v,rfl⟩
    refine ⟨fun p => ⟨(h p).a + (v p).a,(h p).b + (v p).b,(h p).c + (v p).c⟩,?_⟩
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    funext e
    simp [piece]
    ring
  smul_mem' := by
    rintro r f ⟨h,rfl⟩
    refine ⟨fun p => ⟨r • (h p).a,r • (h p).b,r • (h p).c⟩,?_⟩
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro p _
    funext e
    simp [piece]
    ring

theorem piece_mem {p : Slot I J L K} (hp : p ∈ S) (h : Slope I J L K) :
    piece p h ∈ space S := by
  classical
  refine ⟨fun q => if q = p then h else ⟨0,0,0⟩,?_⟩
  rw [Finset.sum_eq_single_of_mem p hp]
  · simp
  · intro q _ hn
    funext e
    simp [hn,piece]

theorem mono (h : S ⊆ R) : space S ≤ space R := by
  rintro f ⟨v,rfl⟩
  exact Submodule.sum_mem _ fun p hp => piece_mem (h hp) _

theorem rank {f : Cube I J L K} (hf : f ∈ space S) :
    CoefficientRankAtMost f (3*S.card) := by
  obtain ⟨h,rfl⟩ := hf
  let t := (S.disjSum S).disjSum S
  refine ⟨_,t, Sum.elim (Sum.elim (fun p => p.1.a) (fun p => p.1.a)) (fun p => (h p).a),
    Sum.elim (Sum.elim (fun p => p.2.b) (fun p => (h p).b)) (fun p => p.1.b),
    Sum.elim (Sum.elim (fun p => (h p).c) (fun p => p.2.c)) (fun p => p.2.c),?_,?_⟩
  · simp [t]; omega
  · intro e
    simp [t,Finset.sum_disjSum,piece,Finset.sum_apply,Finset.sum_add_distrib]

theorem ab {u v : Slope I J L K} (h : (u,v) ∈ S) (f : L → K) :
    (fun e => u.a e.1 * v.b e.2.1 * f e.2.2) ∈ space S := by
  convert piece_mem h ⟨0,0,f⟩ using 1
  funext e
  simp [piece]

theorem ac {u v : Slope I J L K} (h : (u,v) ∈ S) (f : J → K) :
    (fun e => u.a e.1 * v.c e.2.2 * f e.2.1) ∈ space S := by
  convert piece_mem h ⟨0,f,0⟩ using 1
  funext e
  simp [piece]; ring

theorem bc {u v : Slope I J L K} (h : (u,v) ∈ S) (f : I → K) :
    (fun e => u.b e.2.1 * v.c e.2.2 * f e.1) ∈ space S := by
  convert piece_mem h ⟨f,0,0⟩ using 1
  funext e
  simp [piece]; ring

end Bank

structure Cross (I J L K : Type) where
  ab : I → J → K
  ac : I → L → K
  bc : J → L → K
  abc : Cube I J L K

structure Paid (S : Bank I J L K) (z : Cross I J L K) : Prop where
  ab : ∀ f : L → K, (fun e => z.ab e.1 e.2.1 * f e.2.2) ∈ Bank.space S
  ac : ∀ f : J → K, (fun e => z.ac e.1 e.2.2 * f e.2.1) ∈ Bank.space S
  bc : ∀ f : I → K, (fun e => z.bc e.2.1 e.2.2 * f e.1) ∈ Bank.space S
  abc : z.abc ∈ Bank.space S

theorem Paid.mono {S R : Bank I J L K} {z : Cross I J L K} (hz : Paid S z) (h : S ⊆ R) :
    Paid R z := ⟨fun _ => Bank.mono h (hz.ab _),fun _ => Bank.mono h (hz.ac _),
      fun _ => Bank.mono h (hz.bc _),Bank.mono h hz.abc⟩

end MatrixComplexity.RidgePrediction
