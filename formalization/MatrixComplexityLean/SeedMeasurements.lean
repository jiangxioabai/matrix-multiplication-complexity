import MatrixComplexityLean.SeedMixed
import MatrixComplexityLean.SeedVertical
import MatrixComplexityLean.SeedPads

/-! # Converting large infinitesimal responses to border-rank inequalities -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

variable [RCLike F] {L : Lens F K} {Z : Type} [Fintype Z]

variable {E : Energy K (I⊕Z)} {P : MapV K I Z} {M : (I → K) → (I → K) → Z → K}
  {a b z : I → K}

variable (hmv : Moving L E P M) (ht : Terms E.T r)

abbrev active (L : Lens F K) (E : Energy K (I⊕Z)) (P : MapV K I Z) (e : A ↪ I) :=
  L.safe (adj (dropTo (cross E P) e))
abbrev survivors (L : Lens F K) (E : Energy K (I⊕Z)) (P : MapV K I Z) :=
  L.pureSpace (vertical E) (cross E P)
abbrev mixedRows (L : Lens F K) (E : Energy K (I⊕Z)) (P : MapV K I Z) (e : A ↪ I) :=
  L.detected (adj (dropTo (cross E P) e))

include hmv ht

theorem Moving.vertical_bound (e : A ↪ I) (f : B ↪ I)
    (N : (A → F) → (B → F) → Z → F)
    (hl : ∀ (x : A → F) (y : B → F) (u : A → K), (∀ i, L.Near (u i) (x i)) →
      ∀ i, L.Near (M (pad f (L.vec y)) (pad e u) i) (N x y i)) :
    BR (fun (x : active L E P e) (y : B → F) (w : survivors L E P) =>
      dp w.val (N x.val y)) r := by
  choose u hu hc using fun x : active L E P e => x.property
  choose g hg hv hg' using fun w : survivors L E P => pure_iff.mp w.property
  let l (y : B → F) := (hmv.lift _ ((lens_vec L y).pad f)).some
  have hr := ht.minus.pull (fun y => (l y).dir) (fun w => zz I K Z (g w))
    (fun x => base P (pad e (u x)))
  apply push_border (L:=L) hr.rotate.rotate
  intro x y w
  apply (l y).vertical_near (g:=g w) (u:=w.val) (v:=N x.val y)
    (a:=pad e (u x)) _ _ (hg w) (hg' w) (hv w) (hl _ _ _ (hu x))
  · exact TameVec.pad (L:=L) (fun i => (hu x i).limited) _
  · rw [adj_drop]; exact hc x

theorem Moving.mixed_bound (e : A ↪ I) (f : B ↪ I) (k : C ↪ I)
    (N : (A → F) → (B → F) → Z → F)
    (he : ∀ (x : A → K) (w : C → K), M (pad e x) (pad k w) = 0)
    (hf : ∀ (y : B → K) (w : C → K), M (pad f y) (pad k w) = 0)
    (hl : ∀ (x : A → F) (y : B → F) i,
      L.Near (M (pad f (L.vec y)) (pad e (L.vec x)) i) (N x y i)) :
    BR (fun (x : A → F) (y : B → F) (w : mixedRows L E P k) => dp w.val (N x y)) r := by
  choose z hz hw using fun w : mixedRows L E P k => w.property
  let l (x : A → F) := (hmv.lift _ ((lens_vec L x).pad e)).some
  let m (y : B → F) := (hmv.lift _ ((lens_vec L y).pad f)).some
  have hr := ht.minus.pull (fun y => (m y).dir) (fun x => (l x).dir)
    (fun w => base P (pad k (z w)))
  apply push_border (L:=L) hr.swap
  intro x y w
  apply (l x).mixed_near (m y) hmv ((lens_vec L x).pad e)
    (TameVec.pad (L:=L) (x:=z w) (fun i => (hz w i).limited) k) (u:=w.val)
    _ (hl x y) (he _ _) (hf _ _)
  · rw [pad_dir]; exact he _ _
  · rw [pad_dir]; exact he _ _
  · rw [adj_drop]; exact hw w

end MatrixComplexity.LimitedRandomness
