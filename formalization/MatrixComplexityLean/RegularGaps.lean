import MatrixComplexityLean.RegularUniform

/-! # A finite list of graphs and the open bands between them -/

noncomputable section
namespace MatrixComplexity.Tame.Regular

open FirstOrder MatrixProductVerification AnalyticRank Set Filter
open scoped Topology ContDiff

variable {L : Language.{0,0}} [L.Structure ℝ] {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

variable {B : Type} [TopologicalSpace B] {n : ℕ} (τ : ℝ) (a : B → Vec (Fin n))
    (s : Finset (Fin n))

def lowChoice (j : Option (Fin n)) (x : B) : ℝ :=
  Option.elim j 0 (fun i => if i ∈ s then a x i else 0)

def highChoice (j : Option (Fin n)) (x : B) : ℝ :=
  Option.elim j τ (fun i => if i ∈ s then τ else a x i)

def low (x : B) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => lowChoice a s j x)

def high (x : B) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => highChoice τ a s j x)

theorem high_cont {V : Set B} (ha : ∀ i, ContinuousOn (fun x => a x i) V) :
    ContinuousOn (high τ a s) V := by
  apply ContinuousOn.finset_inf'_apply (f:=highChoice τ a s)
  rintro (_|i) _
  · exact continuousOn_const
  change ContinuousOn (fun x => if i ∈ s then τ else a x i) V
  by_cases hi : i ∈ s
  · simp only [hi,if_true]; exact continuousOn_const
  · simp only [hi,if_false]; exact ha i

theorem low_sign {V : Set B} (ha : ∀ x ∈ V, ∀ i, 0 < a x i) :
    (∀ x ∈ V, low a s x = 0) ∨ ∀ x ∈ V, 0 < low a s x := by
  rcases s.eq_empty_or_nonempty with h|⟨i,hi⟩
  · left
    intro x _
    unfold low
    apply le_antisymm
    · apply Finset.sup'_le
      rintro (_|i) _ <;> simp [lowChoice,h]
    exact Finset.le_sup' (fun j => lowChoice a s j x) (Finset.mem_univ none)
  · right
    intro x hx
    apply (Finset.lt_sup'_iff ..).mpr
    exact ⟨some i,Finset.mem_univ _,by simpa [lowChoice,hi] using ha x hx i⟩

theorem in_gap {x : B} {t : ℝ} (h : t ∈ Ioo (low a s x) (high τ a s x)) :
    t ∈ Ioo 0 τ ∧ ∀ i, a x i ≠ t := by
  have h1 := (Finset.sup'_lt_iff ..).mp h.1
  have h2 := (Finset.lt_inf'_iff ..).mp h.2
  refine ⟨⟨h1 none (Finset.mem_univ _),h2 none (Finset.mem_univ _)⟩,fun i => ?_⟩
  by_cases hi : i ∈ s
  · exact ne_of_lt (by simpa [lowChoice,hi] using h1 (some i) (Finset.mem_univ _))
  · exact ne_of_gt (by simpa [highChoice,hi] using h2 (some i) (Finset.mem_univ _))

theorem gap_or_point (x : B) {t : ℝ} (ht : t ∈ Ioo 0 τ) :
    (∃ i, a x i = t) ∨ ∃ s, t ∈ Ioo (low a s x) (high τ a s x) := by
  by_cases h : ∃ i, a x i = t
  · exact Or.inl h
  right
  let C := Finset.univ.filter (fun i => a x i < t)
  refine ⟨C,(Finset.sup'_lt_iff ..).mpr ?_,(Finset.lt_inf'_iff ..).mpr ?_⟩
  · rintro (_|i) _
    · exact ht.1
    by_cases hi : a x i < t <;> simp [lowChoice,C,hi,ht.1]
  · rintro (_|i) _
    · exact ht.2
    by_cases hi : a x i < t
    · simp [highChoice,C,hi,ht.2]
    have he : t < a x i := lt_of_le_of_ne (le_of_not_gt hi) (fun hi' => h ⟨i,hi'.symm⟩)
    simp [highChoice,C,hi,he]

end MatrixComplexity.Tame.Regular
