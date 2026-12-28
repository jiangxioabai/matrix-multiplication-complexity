import MatrixComplexityLean.SeedSlice

/-! # A full-rank readout gives a projected border bound with two terms per gate -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

variable [RCLike F] {L : Lens F K} {T : Type} [Fintype T]
  {S : Implicit K (XYZ p d q) X J T}
namespace Slice
variable (c : Slice L S I)


theorem shadow_witness (w : c.measurements) :
    ∃ z : I → K, ∀ k, L.Near (adj c.readout z k) (w.val k) := by
  obtain ⟨v,⟨z,rfl⟩,h⟩ := w.property
  exact ⟨z,h⟩

theorem recover : Projected (Fin d) c.measurements (2*size J) := by
  choose z hz using c.shadow_witness
  let U := (Set.univ : Set (Mat F (Fin p) (Fin d)))
  let V := (Set.univ : Set (Mat F (Fin d) (Fin q)))
  let a := fun x : U => pad (leftIn (Fin p) (Fin d) (Fin q)) (L.vec x.val)
  let b := fun y : V => pad (rightIn (Fin p) (Fin d) (Fin q)) (L.vec y.val)
  let P := c.post.comp (S.R.comp S.V)
  have hr := (S.second_rank (fun w => adj P (z w))).pull (fun x => c.lift (a x))
    (fun y => c.lift (b y)) id
  apply push_border (L:=L) hr
  intro x y w
  have h : ∀ i, L.Near ((prod2 (a x) (b y) + c.extra (a x) (b y)) i) (mulM x.val y.val i) := by
    intro i
    have he : L.Small (c.extra (a x) (b y) i) :=
      c.error ((lens_vec L x.val).pad _) ((lens_vec L y.val).pad _) _
    have hn : L.Near (prod2 (a x) (b y) i) (mulM x.val y.val i) :=
      pair_near (fun _ => L.near_lift _) (fun _ => L.near_lift _) i
    simpa using hn.add he
  change L.Near (dp (S.secondLift (c.lift (a x)) (c.lift (b y))) (adj P (z w))) _
  rw [← adj_spec]
  unfold P
  rw [← c.second,adj_spec,dp_comm,← dp_triple]
  exact near_dp (hz w) h

include c in
theorem price (hd : 0 < d) (hi : 0 < size I) :
    phi p d q (size I) ≤ 2*(size J : ℝ) := by
  have he := projected c.recover (by simpa using hd) hi c.dim.ge
  simpa only [Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] using he

end Slice

end MatrixComplexity.LimitedRandomness
