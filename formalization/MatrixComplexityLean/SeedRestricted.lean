import MatrixComplexityLean.SeedProduct
import MatrixComplexityLean.SeedMeasurements

/-! # Recovering the same measurements on two restricted product domains -/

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

variable [Fintype P] [Fintype D] [Fintype Q]

variable [RCLike F] {L : Lens F K} {E : Energy K (Raw P D Q⊕P×Q)}
  {N : MapV K (Raw P D Q) (P×Q)}

theorem pair_near {x : Mat F P D} {y : Mat F D Q} {u : Mat K P D} {v : Mat K D Q}
    (hu : ∀ i, L.Near (u i) (x i)) (hv : ∀ i, L.Near (v i) (y i)) (i : P×Q) :
    L.Near (prod2 (pad (leftIn P D Q) u) (pad (rightIn P D Q) v) i) (mulM x y i) := by
  rw [prod2_pair]
  exact near_sum _ fun k _ => (hu _).mul (hv _)

theorem dp_triple (x : Mat F P D) (y : Mat F D Q) (w : Mat F P Q) :
    dp w (mulM x y) = triple x y w := by
  rw [dp_comm,triple_eq]; rfl

theorem Moving.two_domains (h : Moving L E N prod2) (ht : Terms E.T r) :
    RestrictedPair F P D Q (L.count (cross E N)) (L.count (cross E N))
      (Module.finrank F (survivors L E N)) r := by
  let e := leftIn P D Q
  let f := rightIn P D Q
  let U := active L E N e
  let V := active L E N f
  have hx := h.vertical_bound ht e f mulM (fun x y u hu i => by
    rw [prod2_swap]
    exact pair_near (x:=x) (y:=y) (u:=u) (v:=L.vec y) hu (fun j => L.near_lift _) i)
  have hy := h.vertical_bound ht f e (fun y x => mulM x y) (by
    intro y x v hv i
    exact pair_near (x:=x) (y:=y) (u:=L.vec x) (v:=v) (fun j => L.near_lift _) hv i)
  constructor
  refine ⟨U,V,survivors L E N,?_,?_,le_rfl,?_,?_⟩
  · simpa [size] using L.domain_size (cross E N) e
  · simpa [size] using L.domain_size (cross E N) f
  · simp only [dp_triple] at hx
    exact hx.pull id (fun g : (Set.univ : Set (Mat F D Q)) => g.val) id
  · simp only [dp_triple] at hy
    exact hy.flip.pull (fun x : (Set.univ : Set (Mat F P D)) => x.val) id id

theorem Moving.complement (h : Moving L E N prod2) (ht : Terms E.T r)
    (e : A ↪ D) (f : B ↪ D) (hf : ∀ i j, e i ≠ f j) :
    Projected A (mixedRows L E N (slot P Q f)) r := by
  have hh := h.mixed_bound ht ((leftIn P A Q).trans (slot P Q e))
    ((rightIn P A Q).trans (slot P Q e)) (slot P Q f) mulM
    (fun x v => by rw [pad_comp]; exact disjoint_slots _ _ hf _ _)
    (fun y v => by rw [pad_comp]; exact disjoint_slots _ _ hf _ _) (by
      intro x y i
      rw [pad_comp,pad_comp,same_slots,prod2_swap]
      exact pair_near (fun _ => L.near_lift _) (fun _ => L.near_lift _) i)
  simp only [dp_triple] at hh
  exact hh.pull (fun x : (Set.univ : Set (Mat F P A)) => x.val)
    (fun y : (Set.univ : Set (Mat F A Q)) => y.val) id

end MatrixComplexity.LimitedRandomness
