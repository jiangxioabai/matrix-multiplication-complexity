import MatrixComplexityLean.SeedRestricted

/-! # Splitting the inner coordinates and closing the finite per-trace estimate -/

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


theorem slots_cover (e : A ↪ D) (f : B ↪ D) (h : ∀ k, (∃ i, e i=k) ∨ ∃ j, f j=k)
    (x : Raw P D Q) : (∃ i, slot P Q e i = x) ∨ ∃ i, slot P Q f i = x := by
  rcases x with ⟨i,k⟩|⟨k,j⟩
  · rcases h k with ⟨a,rfl⟩|⟨b,rfl⟩
    · exact Or.inl ⟨.inl (i,a),rfl⟩
    · exact Or.inr ⟨.inl (i,b),rfl⟩
  · rcases h k with ⟨a,rfl⟩|⟨b,rfl⟩
    · exact Or.inl ⟨.inr (a,j),rfl⟩
    · exact Or.inr ⟨.inr (b,j),rfl⟩

theorem bisection (d : ℕ) :
    ∃ (e : Fin (d/2) ↪ Fin d) (f : Fin (d-d/2) ↪ Fin d),
      (∀ i j, e i ≠ f j) ∧ (∀ k, (∃ i, e i=k) ∨ ∃ j, f j=k) := by
  let t : Fin (d/2) ⊕ Fin (d-d/2) ≃ Fin d :=
    finSumFinEquiv.trans (finCongr (by omega))
  refine ⟨⟨fun i => t (.inl i),t.injective.comp Sum.inl_injective⟩,
    ⟨fun j => t (.inr j),t.injective.comp Sum.inr_injective⟩,fun i j =>
      t.injective.ne (by simp),fun k => ?_⟩
  obtain ⟨i|j,rfl⟩ := t.surjective k
  · exact Or.inl ⟨i,rfl⟩
  · exact Or.inr ⟨j,rfl⟩

abbrev XY (p d q : ℕ) := Raw (Fin p) (Fin d) (Fin q)
abbrev Zed (p q : ℕ) := Fin p × Fin q
abbrev XYZ (p d q : ℕ) := XY p d q ⊕ Zed p q

section
variable {L : Lens ℝ K} {E : Energy K (XYZ p d q)} {N : MapV K (XY p d q) (Zed p q)}

theorem Moving.parts (h : Moving L E N prod2) (ht : Terms E.T r) :
    SplitMeasurements p d q (L.count (cross E N)) r := by
  obtain ⟨e,f,he,hf⟩ := bisection d
  have H := h.complement ht e f he
  have G := h.complement ht f e (fun i j => (he j i).symm)
  let M := cross E N
  let a := dropTo M (slot (Fin p) (Fin q) e)
  let b := dropTo M (slot (Fin p) (Fin q) f)
  refine ⟨L.count b,L.count a,_,_,L.count_drop _ _,L.count_drop _ _,?_,?_,?_,H,G⟩
  · rw [add_comm]
    exact L.count_split _ _ _ (slots_cover e f hf)
  · exact (L.adj_count b).ge
  · exact (L.adj_count a).ge

theorem Moving.budget (h : Moving L E N prod2) (ht : Terms E.T (4*m))
    (hh : linearSize E.H ≤ 3*m) (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) :
    Allocation p d q (L.count (merge (vertical E) (cross E N))) m := by
  let W := vertical E
  let J := cross E N
  have h1 := L.rank_sum (merge W J)
  have h2 : size (Zed p q) = p*q := by simp [size,Zed]
  rw [h2] at h1
  have hs : L.count (merge W J) ≤ p*q := by omega
  have hm := (L.count_upper (merge W J)).trans ((merged_bound E N).trans hh)
  refine ⟨hs,hm,fun he => combine_recovery hp hd hq he hs hm (fun _ => ?_)⟩
  have hl : L.count J ≤ L.count (merge W J) :=
    L.count_drop (merge W J) Sum.inr
  exact ⟨_,_,hl,L.pure_size W J,h.parts ht,h.two_domains ht⟩

end

end MatrixComplexity.LimitedRandomness
