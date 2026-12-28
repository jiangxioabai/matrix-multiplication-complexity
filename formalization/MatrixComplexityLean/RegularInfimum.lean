import MatrixComplexityLean.RegularFibers

/-! # Definable piecewise maps and lower endpoints of real fibers -/

noncomputable section
namespace MatrixComplexity.Tame.Regular

open FirstOrder MatrixProductVerification AnalyticRank Set Filter
open scoped Topology ContDiff

variable {L : Language.{0,0}} [L.Structure ℝ] {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

theorem branches {p : Vec X → Prop} [DecidablePred p] {f g : Vec X → ℝ}
    (hp : Form L p) (hf : Fn L f) (hg : Fn L g) :
    Fn L fun x => if p x then f x else g x := by
  change Form L (fun q : Vec (Option X) =>
    (if p (q ∘ some) then f (q ∘ some) else g (q ∘ some)) = q none)
  have h := read hp some
  have h1 : Form L (fun q : Vec (Option X) => f (q ∘ some) = q none) := hf
  have h2 : Form L (fun q : Vec (Option X) => g (q ∘ some) = q none) := hg
  exact ((h.and h1).or (h.neg.and h2)).iff_of fun x => by
    by_cases he : p (x ∘ some) <;> simp [he]

variable {R : Vec X → ℝ → Prop}

theorem Fiber.pull (hr : Fiber L R) {f : Vec Y → Vec X} {g : Vec Y → ℝ}
    (hf : DefinableMap L univ f) (hg : Fn L g) :
    Form L fun y => R (f y) (g y) := by
  have hd : DefinableMap L univ (fun y => Sum.elim (f y) (fun _ : Unit => g y)) := by
    rintro (i|_)
    · exact hf i
    · exact hg
  exact Form.pull (p:=fun q : Vec (X ⊕ Unit) => R (q ∘ Sum.inl) (q (.inr ()))) hr hd

theorem Fiber.exists (hr : Fiber L R) : Form L fun x => ∃ t, R x t := exR hr

theorem glb_def (F : ExpField L) (hr : Fiber L R) :
    Fiber L fun x t => IsGLB {z | R x z} t := by
  let A := X ⊕ Unit
  let a : Vec A → Vec X := fun q => q ∘ Sum.inl
  let b : Vec A → ℝ := fun q => q (.inr ())
  let lb (x : Vec X) (c : ℝ) := ∀ t, R x t → c ≤ t
  have hl {Y : Type} [Fintype Y] {u : Vec Y → Vec X} {v : Vec Y → ℝ}
      (hu : DefinableMap L univ u) (hv : Fn L v) : Form L fun q => lb (u q) (v q) := by
    apply allR
    let m : Vec (Y ⊕ Unit) → Vec Y := fun q => q ∘ Sum.inl
    have hm : DefinableMap L univ m := fun i => coord L _
    have ht := coord L (X:=Y ⊕ Unit) (.inr ())
    have hu' : DefinableMap L univ (fun q => u (m q)) := fun i => bind (hu i) hm
    exact (hr.pull hu' ht).imp (leq F (bind hv hm) ht)
  have hm : Form L fun q : Vec A => lb (a q) (b q) ∧ ∀ c, lb (a q) c → c ≤ b q := by
    apply Form.and
    · exact hl (u:=a) (v:=b) (fun i => coord L _) (coord L _)
    apply allR
    have hc := coord L (X:=A ⊕ Unit) (.inr ())
    exact (hl (u:=fun q => a (q ∘ Sum.inl)) (fun i => coord L _) hc).imp
      (leq F hc (coord L (X:=A ⊕ Unit) (.inl (.inr ()))))
  apply hm.iff_of
  intro q
  exact ⟨fun h => ⟨fun _ hy => h.1 _ hy,fun _ hy => h.2 _ (fun _ hz => hy hz)⟩,
    fun h => ⟨fun _ hy => h.1 hy,fun _ hy => h.2 (fun {z} hz => hy _ hz)⟩⟩

theorem select_min (F : ExpField L) (hr : Fiber L R) (hb : ∀ x t, R x t → 0 ≤ t) :
    ∃ f : Vec X → ℝ, Fn L f ∧ ∀ x, (∃ t, R x t) → IsGLB {t | R x t} (f x) := by
  obtain ⟨g,hg,he⟩ := definable_partial_extension
    (R:={q : Vec (X ⊕ Unit) | IsGLB {t | R (q ∘ Sum.inl) t} (q (.inr ()))})
    (glb_def F hr) (by
      intro x y z hy hz
      have ha : IsGLB {t | R x t} (y ()) := hy
      have hb' : IsGLB {t | R x t} (z ()) := hz
      funext i
      cases i
      exact ha.unique hb')
  refine ⟨fun x => g x (),hg (),fun x hn => ?_⟩
  have h : IsGLB {t | R x t} (sInf {t | R x t}) := isGLB_csInf hn ⟨0,fun _ ht => hb x _ ht⟩
  change IsGLB _ (g x ())
  rw [he x (fun _ => sInf {t | R x t}) h]
  exact h

end MatrixComplexity.Tame.Regular
