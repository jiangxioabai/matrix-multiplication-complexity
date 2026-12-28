import MatrixComplexityLean.RidgeAlgorithms

/-! # Vector operations with constants and saved wires -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]


namespace Stage

open ArithmeticFormula

variable {s t : ℕ} {A : Stage (univ : Set (Data X)) s} {Z : Stage (univ : Set (Data X)) t}

def Free (A : Stage (univ : Set (Data X)) s) (f : Scalar X) :=
  A.Has f ∨ ∃ c, ∀ x, f x = c

theorem Free.const (c : ℝ) : A.Free (fun _ => c) := Or.inr ⟨c,fun _ => rfl⟩

theorem Free.next {f : Scalar X} (h : A.Free f) (ha : A.Carries Z) : Z.Free f := h.imp_left ha

def Vec (A : Stage (univ : Set (Data X)) s) (f : Data X → Data I) :=
  ∀ i, A.Free (fun x => f x i)

theorem Vec.next {f : Data X → Data I} (h : A.Vec f) (ha : A.Carries Z) : Z.Vec f :=
  fun i => (h i).next ha

theorem attach [Fintype I] [Fintype J] (A : Stage (univ : Set (Data X)) s) {g : Data I → Data J} (hg : DF g t)
    (f : Data X → Data I) (h : A.Vec f) :
    ∃ Z : Stage (univ : Set (Data X)) (s+t), A.Carries Z ∧ ∀ j, Z.Has (fun x => g (f x) j) := by
  classical
  letI := A.finite
  have hr (i : I) : ∃ p : ℝ ⊕ A.ports, ∀ x, Sum.elim id (A.read x) p = f x i := by
    rcases h i with ⟨u,hu⟩ | ⟨c,hc⟩
    · exact ⟨.inr u,hu⟩
    · exact ⟨.inl c,fun x => (hc x).symm⟩
  choose p hp using hr
  let q := fun (x : Data A.ports) i => Sum.elim id x (p i)
  have hq : DF q 0 := hardwire _ (by
    intro i; unfold q
    cases p i with
    | inl c => exact Or.inl ⟨c,fun _ => rfl⟩
    | inr u => exact Or.inr ⟨u,fun _ => rfl⟩)
  have he (x) : q (A.read x) = f x := funext fun i => hp i x
  have hd := hq.thenDo hg
  rw [zero_add] at hd
  obtain ⟨Z,hZ,hz⟩ := A.append hd A.read (fun i => ⟨i, fun _ => rfl⟩)
  simp only [he] at hz
  exact ⟨Z,hZ,hz⟩

theorem mulVec {m p : ℕ} (A : Stage (univ : Set (Data X)) s)
    (M : Data X → Design m p ℝ) (v : Data X → Data (Fin p))
    (hm : ∀ i j, A.Free (fun x => M x i j)) (hv : A.Vec v) :
    ∃ Z : Stage (univ : Set (Data X)) (s+m*(p*2)), A.Carries Z ∧ Z.Vec (fun x => M x *ᵥ v x) := by
  let f := fun (x : Data X) => Sum.elim (pack (M x)) (v x)
  have h : A.Vec f := by rintro (⟨i,j⟩|i); exact hm i j; exact hv i
  have hd := df_dot (fun (i : Fin m) (j : Fin p) => Sum.inl (i,j)) (fun _ j => Sum.inr j)
  simp only [Fintype.card_fin] at hd
  obtain ⟨Z,hZ,hz⟩ := A.attach hd f h
  exact ⟨Z,hZ,fun i => Or.inl (hz i)⟩

theorem dot {p : ℕ} {v u : Data X → Data (Fin p)} (hv : A.Vec v) (hu : A.Vec u) :
    ∃ Z : Stage (univ : Set (Data X)) (s+p*2), A.Carries Z ∧ Z.Free (fun x => v x ⬝ᵥ u x) := by
  let f := fun (x : Data X) => Sum.elim (v x) (u x)
  have h : A.Vec f := by rintro (i|i); exact hv i; exact hu i
  have hd := df_dot (fun (_ : Unit) (j : Fin p) => Sum.inl j) (fun _ j => Sum.inr j)
  rw [Fintype.card_fin,Fintype.card_unit,one_mul] at hd
  obtain ⟨Z,hZ,hz⟩ := A.attach hd f h
  exact ⟨Z,hZ,Or.inl (hz ())⟩

theorem Vec.op [Fintype I] {v u : Data X → Data I} (hv : A.Vec v) (hu : A.Vec u) (op : Operation) :
    ∃ Z : Stage (univ : Set (Data X)) (s+Fintype.card I), A.Carries Z ∧
      Z.Vec (fun x i => op.value (v x i) (u x i)) := by
  let f := fun (x : Data X) => Sum.elim (v x) (u x)
  have h : A.Vec f := by rintro (i|i); exact hv i; exact hu i
  obtain ⟨Z,hZ,hz⟩ := A.attach (df_op op Sum.inl Sum.inr) f h
  exact ⟨Z,hZ,fun i => Or.inl (hz i)⟩

theorem plus {u v : Scalar X} (hu : A.Free u) (hv : A.Free v) :
    ∃ Z : Stage (univ : Set (Data X)) (s+1), A.Carries Z ∧ Z.Free (fun x => u x + v x) := by
  have ha : A.Vec (fun x (_:Unit) => u x) := fun _ => hu
  have hb : A.Vec (fun x (_:Unit) => v x) := fun _ => hv
  obtain ⟨Z,hZ,hz⟩ := ha.op hb .add
  exact ⟨Z,hZ,hz ()⟩

theorem finish [Fintype I] (A : Stage (univ : Set (Data X)) s) (f : Data X → Data I)
    (h : A.Vec f) : AC univ f s := by
  obtain ⟨Z,_,hz⟩ := A.attach (CircuitWork.read true univ (id : I → I)) f h
  exact Z.out f hz

end Stage

end MatrixComplexity.RidgePrediction
