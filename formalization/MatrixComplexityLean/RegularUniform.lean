import MatrixComplexityLean.RegularFibers

/-! # Continuous enumeration of exceptional points on an open base -/

noncomputable section
namespace MatrixComplexity.Tame.Regular

open FirstOrder MatrixProductVerification AnalyticRank Set Filter
open scoped Topology ContDiff

variable {L : Language.{0,0}} [L.Structure ℝ] {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

variable {R : Vec X → ℝ → Prop}

theorem Fiber.uniform (F : ExpField L) (o : OMinimal L) (hr : Fiber L R)
    (thin : ∀ V : Set (Vec X), IsOpen V → V.Nonempty → ∀ q : Window,
      (∀ x ∈ V, ∀ t ∈ band q, R x t) → False)
    {U : Set (Vec X)} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ (V : Set (Vec X)) (n : ℕ) (a : Vec X → Vec (Fin n)), IsOpen V ∧ V.Nonempty ∧
      V ⊆ U ∧ (∀ i, ContinuousOn (fun x => a x i) V) ∧ ∀ x ∈ V, Enum R n x (a x) := by
  let P : Window ⊕ ℕ → Vec X → Prop := Sum.elim (fun q x => ∀ t ∈ band q, R x t)
    (fun n x => ∃ y, Enum R n x y)
  have hp (j) : Form L (P j) := by
    cases j with
    | inl q => exact hr.covers F q
    | inr n => exact Form.existsVec (p:=Enum R n) (hr.enums F n)
  have hc (x) (_ : x ∈ U) : ∃ j, P j x := by
    rcases finite_or_band o (S:={t | R x t}) (hr.atPoint x) with h|h
    · obtain ⟨n,h⟩ := enum_exists h
      exact ⟨.inr n,h⟩
    obtain ⟨q,h⟩ := h
    exact ⟨.inl q,fun t ht => h ht⟩
  obtain ⟨j,V,hv,hm,hs,h⟩ := (homogeneous F o X).cover P hp ho hn hc
  cases j with
  | inl q => exact (thin V hv hm q h).elim
  | inr n =>
    obtain ⟨g,hg,he⟩ := definable_partial_extension
      (R:={q : Vec (X ⊕ Fin n) | Enum R n (q ∘ Sum.inl) (q ∘ Sum.inr)})
      (hr.enums F n) (fun x y z hy hz => enum_unique (x:=x) (y:=y) (z:=z) (R:=R) hy hz)
    have hg' (x) (hx : x ∈ V) : Enum R n x (g x) := by
      obtain ⟨y,hy⟩ := h x hx
      rw [he x y hy]
      exact hy
    have ht := Generic.all (p:=fun i x => ContinuousAt (fun z => g z i) x)
      (fun i => generic_cont F o (hg i))
    obtain ⟨W,hw,hm',hs',h'⟩ := ht V hv hm
    exact ⟨W,n,g,hw,hm',hs'.trans hs,fun i x hx => (h' _ hx i).continuousWithinAt,
      fun x hx => hg' _ (hs' hx)⟩

end MatrixComplexity.Tame.Regular
