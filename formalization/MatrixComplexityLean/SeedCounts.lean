import MatrixComplexityLean.SeedPairing

/-! # Allocating perturbation directions without a condition number loss -/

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

def stack (M : A → MapV K I J) : MapV K I (A×J) where
  toFun v t := M t.1 v t.2
  map_add' x y := by funext; simp
  map_smul' c x := by funext; simp

theorem count_stack (L : Lens F K) (M : A → MapV K I J) :
    L.count (stack M) ≤ ∑ i, L.count (M i) := by
  have he (y : L.detected (stack M)) (i : A) :
      (fun j => y.val (i,j)) ∈ L.detected (M i) := by
    obtain ⟨x,hx,h⟩ := y.property
    exact ⟨x,hx,fun j => h (i,j)⟩
  let E : L.detected (stack M) →ₗ[F] (∀ i, L.detected (M i)) :=
    ⟨⟨fun y i => ⟨_,he y i⟩,by intros; rfl⟩,by intros; rfl⟩
  have hi : Function.Injective E := by
    intro x y h
    apply Subtype.ext
    exact funext fun ⟨i,j⟩ => congrFun (congrArg Subtype.val (congrFun h i)) j
  simpa only [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hi

theorem allocation (L : Lens F K) (M : A → MapV K I J) (v : I → A → J → K)
    (hv : ∀ j i k, L.Small (v j i k))
    (h : ∀ y : I → K, ∀ j, ∑ i, dp (M i y) (v j i) = y j) :
    size I ≤ ∑ i, L.count (M i) := by
  have he : L.safe (stack M) = ⊥ := by
    apply bot_unique
    rintro x ⟨y,hy,hu⟩
    rw [Submodule.mem_bot]
    funext j
    apply (hy j).unique
    rw [← h y j]
    apply small_sum
    intro i
    rw [dp_comm]
    exact small_dp (hv j i) fun k => hu (i,k)
  have hs := L.rank_sum (stack M)
  rw [he,finrank_bot,zero_add] at hs
  exact hs ▸ L.count_stack M

theorem count_upper (L : Lens F K) (M : MapV K I J) :
    L.count M ≤ Module.finrank K (LinearMap.range M) := by
  rw [← L.shadow_rank (LinearMap.range M)]
  apply Submodule.finrank_mono
  rintro x ⟨y,_,h⟩
  exact ⟨_,⟨y,rfl⟩,h⟩

def dropTo (M : MapV K I J) (e : A → J) : MapV K I A where
  toFun x a := M x (e a)
  map_add' x y := by funext; simp
  map_smul' c x := by funext; simp

theorem count_drop (L : Lens F K) (M : MapV K I J) (e : A → J) :
    L.count (dropTo M e) ≤ L.count M := by
  have he : L.safe M ≤ L.safe (dropTo M e) := by
    rintro x ⟨y,hy,h⟩
    exact ⟨y,hy,fun a => h (e a)⟩
  have := Submodule.finrank_mono he
  have h1 := L.rank_sum M
  have h2 := L.rank_sum (dropTo M e)
  omega

theorem count_split (L : Lens F K) (M : MapV K I J) (e : A → J) (f : B → J)
    (he : ∀ j, (∃ a, e a = j) ∨ ∃ b, f b = j) :
    L.count M ≤ L.count (dropTo M e) + L.count (dropTo M f) := by
  have mem {X : Type} (p : X → J) (y : L.detected M) :
      (fun j => y.val (p j)) ∈ L.detected (dropTo M p) := by
    obtain ⟨x,hx,h⟩ := y.property
    exact ⟨x,hx,fun j => h (p j)⟩
  let E : L.detected M →ₗ[F] L.detected (dropTo M e) × L.detected (dropTo M f) :=
    ⟨⟨fun y => (⟨_,mem e y⟩,⟨_,mem f y⟩),by intros; rfl⟩,by intros; rfl⟩
  have hi : Function.Injective E := by
    intro x y h
    apply Subtype.ext
    funext j
    rcases he j with ⟨a,rfl⟩|⟨b,rfl⟩
    · exact congrFun (congrArg Subtype.val (congrArg Prod.fst h)) a
    · exact congrFun (congrArg Subtype.val (congrArg Prod.snd h)) b
  simpa only [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective hi

end Lens

end MatrixComplexity.LimitedRandomness
