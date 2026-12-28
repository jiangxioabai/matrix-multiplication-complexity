import MatrixComplexityLean.RegularChart

/-! # The cylindrical smoothness statement for real verification -/

noncomputable section
namespace MatrixComplexity.Tame.Regular

open FirstOrder MatrixProductVerification AnalyticRank Set Filter
open scoped Topology ContDiff

variable {L : Language.{0,0}} [L.Structure ℝ] {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- Only the stated open-base consequence of cell decomposition is
needed here. Graphs record the exceptional times. Arbitrary splits of
the graph indices index the bands, with empty bands allowed. -/
theorem cylinders (F : ExpField L) (o : OMinimal L) : CylindricalC2 L := by
  classical
  intro I J D E _ _ _ _ g hg U hu hn τ _
  obtain ⟨V,n,a,hV,hm,hs,hc,hpos,hd⟩ := good_chart F o hg U hu hn τ
  let A := Fin n ⊕ Finset (Fin n)
  let c : A → BlockSpace I J D → Set ℝ :=
    Sum.elim (fun i x => {a x i}) (fun s x => Ioo (low a s x) (high τ a s x))
  let e := Fintype.equivFin A
  refine ⟨V,Fintype.card A,c ∘ e.symm,hV,hm,hs,?_,?_⟩
  · intro x hx t ht
    rcases gap_or_point τ a x ht with ⟨i,hi⟩|⟨s,h⟩
    · refine ⟨e (.inl i),?_⟩
      rw [Function.comp_apply,e.symm_apply_apply]
      exact mem_singleton_iff.mpr hi.symm
    · refine ⟨e (.inr s),?_⟩
      rw [Function.comp_apply,e.symm_apply_apply]
      exact h
  · intro i
    rw [Function.comp_apply]
    rcases e.symm i with j|s
    · exact Or.inl ⟨fun x => a x j,fun _ _ => rfl⟩
    refine Or.inr ⟨low a s,high τ a s,high_cont τ a s hc,low_sign a s hpos,
      fun _ _ => rfl,fun x hx t ht => ?_⟩
    have h := in_gap τ a s ht
    exact hd x hx t h.1 h.2

theorem smooth_decomposition : SmoothCellDecomposition := fun _ _ F o => cylinders F o

end MatrixComplexity.Tame.Regular
