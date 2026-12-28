import MatrixComplexityLean.SeedCounts

/-! # Directions surviving after the mixed part is eliminated -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Lens

variable {K : Type} [RCLike F] [Field K] {L : Lens F K}
variable {x y : K} {a b : F}

variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C]

def merge (H : MapV K I J) (M : MapV K I A) : MapV K I (J⊕A) where
  toFun x := Sum.elim (H x) (M x)
  map_add' u v := by ext i; cases i <;> simp
  map_smul' c u := by ext i; cases i <;> simp

def pureSpace (L : Lens F K) (H : MapV K I J) (M : MapV K I A) :=
  (L.detected (merge H M)).comap
    (show MapV F J (J⊕A) from ⟨⟨fun y => Sum.elim y 0,
      by intros; ext i; cases i <;> simp⟩,by intros; ext i; cases i <;> simp⟩)

theorem pure_iff {H : MapV K I J} {M : MapV K I A} {z : J → F} :
    z ∈ L.pureSpace H M ↔ ∃ g, (∀ i, L.Small (g i)) ∧
      (∀ j, L.Near (H g j) (z j)) ∧ (∀ a, L.Small (M g a)) := by
  constructor
  · rintro ⟨g,hg,h⟩
    exact ⟨g,hg,fun j => h (.inl j),fun a => h (.inr a)⟩
  · rintro ⟨g,hg,h,h'⟩
    exact ⟨g,hg,Sum.rec h h'⟩

theorem pure_size (L : Lens F K) (H : MapV K I J) (M : MapV K I A) :
    L.count (merge H M) ≤ Module.finrank F (L.pureSpace H M) + L.count M := by
  let U := L.detected (merge H M)
  let T : U →ₗ[F] (A → F) :=
    ⟨⟨fun y a => y.val (.inr a),by intros; rfl⟩,by intros; rfl⟩
  have ht : LinearMap.range T ≤ L.detected M := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨v,hv,h⟩ := x.property
    exact ⟨v,hv,fun a => h (.inr a)⟩
  have he (x : LinearMap.ker T) : (fun j => x.val.val (.inl j)) ∈ L.pureSpace H M := by
    obtain ⟨v,hv,h⟩ := x.val.property
    refine pure_iff.mpr ⟨v,hv,fun j => h (.inl j),fun a => ?_⟩
    have h0 : x.val.val (.inr a) = 0 := congrFun (show T x.val = 0 from x.property) a
    simpa only [h0] using! h (.inr a)
  let R : (LinearMap.ker T) →ₗ[F] L.pureSpace H M :=
    ⟨⟨fun x => ⟨_,he x⟩,by intros; rfl⟩,by intros; rfl⟩
  have hi : Function.Injective R := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    cases i with
    | inl i => exact congrFun (congrArg Subtype.val h) i
    | inr j => exact congrFun (show T x.val = T y.val from x.property.trans y.property.symm) j
  change Module.finrank F U ≤ _
  rw [← T.finrank_range_add_finrank_ker,add_comm]
  exact Nat.add_le_add (LinearMap.finrank_le_finrank_of_injective hi) (Submodule.finrank_mono ht)

theorem domain_size (L : Lens F K) (M : MapV K I J) (e : A → J) :
    size A ≤ Module.finrank F (L.safe (adj (dropTo M e))) + L.count M := by
  rw [← L.rank_sum (adj (dropTo M e)),adj_count]
  exact Nat.add_le_add_left (L.count_drop M e) _

end Lens

end MatrixComplexity.LimitedRandomness
