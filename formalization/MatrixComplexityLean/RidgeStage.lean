import MatrixComplexityLean.RidgeSchur
import MatrixComplexityLean.TranscendentalWork
import MatrixComplexityLean.WeightedProductWork

/-! # Appending computed quantities while sharing every existing wire -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

open ArithmeticFormula

variable {U : Set (Data X)} {s t w m : ℕ}

abbrev AC (U : Set (Data I)) (f : Data I → Data J) (s : ℕ) := Budget U f s 0

structure Stage (U : Set (Data X)) (s : ℕ) where
  ports : Type
  finite : Fintype ports
  read : Data X → Data ports
  built : AC U read s

namespace Stage

variable {R : Stage U s} {T : Stage U t}

def start [Fintype X] (U : Set (Data X)) : Stage U 0 := ⟨X,inferInstance,id,Budget.read U id⟩

def Has (R : Stage U s) (f : Scalar X) := ∃ i, ∀ x, R.read x i = f x

def Carries (R : Stage U s) (T : Stage U t) := ∀ {f}, R.Has f → T.Has f

def HasMat (R : Stage U s) (A : Data X → Matrix I J ℝ) :=
  ∀ i j, R.Has (fun x => A x i j)

theorem HasMat.next {A : Data X → Matrix I J ℝ} (ha : R.HasMat A) (h : R.Carries T) :
    T.HasMat A := fun i j => h (ha i j)

theorem HasMat.tr {A : Data X → Matrix I J ℝ} (ha : R.HasMat A) :
    R.HasMat (fun x => (A x)ᵀ) := fun i j => ha j i

theorem Carries.trans {Z : Stage U w} (h : R.Carries T) (g : T.Carries Z) :
    R.Carries Z := fun hi => g (h hi)

theorem out (R : Stage U s) (f : Data X → Data I) (h : ∀ i, R.Has (fun x => f x i)) :
    AC U f s := by
  choose p hp using h
  exact (R.built.view p).congr fun x i => hp i x

theorem extend [Fintype J] (R : Stage U s) {V : Set (Data I)} (f : Data X → Data I)
    (h : ∀ i, R.Has (fun x => f x i)) {g : Data I → Data J} (hg : AC V g t)
    (hm : MapsTo f U V) :
    ∃ T : Stage U (s+t), R.Carries T ∧ ∀ j, T.Has (fun x => g (f x) j) := by
  letI := R.finite
  choose p hp using h
  let V' := {x : Data R.ports | (fun i => x (p i)) ∈ V}
  have hq := (Budget.read V' p).compOn hg (fun x hx => hx)
  rw [zero_add] at hq
  have hh (x) : (fun i => R.read x (p i)) = f x := funext fun i => hp i x
  have hv : MapsTo R.read U V' := fun x hx => by
    change (fun i => R.read x (p i)) ∈ V
    rw [hh]; exact hm hx
  let T : Stage U (s+t) := ⟨R.ports ⊕ J,inferInstance,_,R.built.seqKeep hq hv⟩
  refine ⟨T,?_,?_⟩
  · rintro z ⟨i,hi⟩; exact ⟨.inl i,hi⟩
  · intro j
    refine ⟨.inr j,fun x => ?_⟩
    change g (fun i => R.read x (p i)) j = g (f x) j
    rw [hh]

theorem append [Fintype J] (R : Stage U s) {g : Data I → Data J} (hg : DF g t)
    (f : Data X → Data I) (h : ∀ i, R.Has (fun x => f x i)) :
    ∃ T : Stage U (s+t), R.Carries T ∧ ∀ j, T.Has (fun x => g (f x) j) :=
  R.extend f h (Budget.of_df hg univ) (fun _ _ => trivial)

variable [Fintype I] [Fintype J] [Fintype L] {A B : Data X → Matrix I J ℝ}

theorem HasMat.mul {C : Data X → Matrix J L ℝ} (ha : R.HasMat A) (hc : R.HasMat C)
    (hi : Fintype.card I ≤ m) (hj : Fintype.card J ≤ m) (hl : Fintype.card L ≤ m) :
    ∃ T : Stage U (s+rectWork m m m), R.Carries T ∧ T.HasMat (fun x => A x * C x) := by
  let f := fun x => Sum.elim (fun i : I × J => A x i.1 i.2) (fun j : J × L => C x j.1 j.2)
  have hf : ∀ i, R.Has (fun x => f x i) := by rintro (i|j); exact ha _ _; exact hc _ _
  obtain ⟨T,hT,ht⟩ := R.append ((rectWork_spec _ _ _).get hi hj hl) f hf
  exact ⟨T,hT,fun i j => ht (i,j)⟩

theorem HasMat.op (ha : R.HasMat A) (hb : R.HasMat B) (p : Operation) :
    ∃ T : Stage U (s+Fintype.card I*Fintype.card J), R.Carries T ∧
      T.HasMat (fun x => Matrix.of fun i j => p.value (A x i j) (B x i j)) := by
  let f := fun x => Sum.elim (fun i : I × J => A x i.1 i.2) (fun j : I × J => B x j.1 j.2)
  have hf : ∀ i, R.Has (fun x => f x i) := by rintro (i|j); exact ha _ _; exact hb _ _
  have hd := df_op p (Sum.inl : I × J → (I × J) ⊕ (I × J)) Sum.inr
  rw [Fintype.card_prod] at hd
  obtain ⟨T,hT,ht⟩ := R.append hd f hf
  exact ⟨T,hT,fun i j => ht (i,j)⟩

theorem HasMat.neg (ha : R.HasMat A) :
    ∃ T : Stage U (s+Fintype.card I*Fintype.card J), R.Carries T ∧ T.HasMat (fun x => -(A x)) := by
  have hd := df_scale (fun _ => -1) (id : I × J → I × J)
  rw [Fintype.card_prod] at hd
  obtain ⟨T,hT,ht⟩ := R.append hd (fun x i => A x i.1 i.2) (fun i => ha _ _)
  refine ⟨T,hT,fun i j => ?_⟩
  simpa using ht (i,j)

end Stage

end MatrixComplexity.RidgePrediction
