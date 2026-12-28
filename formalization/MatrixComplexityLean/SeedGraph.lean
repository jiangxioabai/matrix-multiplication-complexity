import MatrixComplexityLean.SeedShadow

/-! # The limiting graph of a moving linear map -/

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

abbrev MapV (K I J : Type) [Field K] := (I → K) →ₗ[K] (J → K)

def vec (L : Lens F K) (v : I → F) (i : I) := L.lift (v i)

def detected (L : Lens F K) (M : MapV K I J) : Submodule F (J → F) where
  carrier := {v | ∃ x, (∀ i, L.Small (x i)) ∧ ∀ j, L.Near (M x j) (v j)}
  zero_mem' := ⟨0,fun _ => L.small_zero,by rw [map_zero]; exact fun _ => L.small_zero⟩
  add_mem' := by
    rintro a b ⟨x,hx,ha⟩ ⟨y,hy,hb⟩
    exact ⟨x+y,fun i => by simpa using (hx i).add (hy i),
      by rw [map_add]; exact fun j => (ha j).add (hb j)⟩
  smul_mem' := by
    rintro a b ⟨y,hy,hb⟩
    exact ⟨L.lift a • y,fun i => (hy i).left (L.near_lift _).limited,
      by rw [map_smul]; exact fun j => (L.near_lift a).mul (hb j)⟩

def safe (L : Lens F K) (M : MapV K I J) : Submodule F (I → F) where
  carrier := {v | ∃ x, (∀ i, L.Near (x i) (v i)) ∧ ∀ j, L.Limited (M x j)}
  zero_mem' := ⟨0,fun _ => L.small_zero,by rw [map_zero]; exact fun _ => L.small_zero.limited⟩
  add_mem' := by
    rintro a b ⟨x,hx,ha⟩ ⟨y,hy,hb⟩
    exact ⟨x+y,fun i => (hx i).add (hy i),
      by rw [map_add]; exact fun j => (ha j).add (hb j)⟩
  smul_mem' := by
    rintro a b ⟨y,hy,hb⟩
    exact ⟨L.lift a • y,fun i => (L.near_lift a).mul (hy i),
      by rw [map_smul]; exact fun j => (L.near_lift a).limited.mul (hb j)⟩

def graphMap (M : MapV K I J) : MapV K I (I⊕J) where
  toFun x := Sum.elim x (M x)
  map_add' f g := by ext i; cases i <;> simp
  map_smul' a f := by ext i; cases i <;> simp

def graph (L : Lens F K) (M : MapV K I J) := L.shadow (LinearMap.range (graphMap M))

theorem graph_rank (L : Lens F K) (M : MapV K I J) : Module.finrank F (L.graph M) = size I := by
  have hi : Function.Injective (graphMap M) :=
    fun x y h => funext fun i => congrFun h (Sum.inl i)
  rw [graph,shadow_rank,LinearMap.finrank_range_of_inj hi,Module.finrank_pi]

def fst (L : Lens F K) (M : MapV K I J) : L.graph M →ₗ[F] (I → F) :=
  ⟨⟨fun x i => x.val (.inl i),by intros; rfl⟩,by intros; rfl⟩

theorem first_range (L : Lens F K) (M : MapV K I J) :
    LinearMap.range (L.fst M) = L.safe M := by
  ext f
  constructor
  · rintro ⟨⟨x,y,⟨z,rfl⟩,he⟩,rfl⟩
    exact ⟨z,fun i => he (.inl i),fun j => (he (.inr j)).limited⟩
  · rintro ⟨x,hx,h⟩
    choose g hg using h
    refine ⟨⟨Sum.elim f g,_,⟨x,rfl⟩,?_⟩,rfl⟩
    exact Sum.rec hx hg

def last (L : Lens F K) (M : MapV K I J) : (LinearMap.ker (L.fst M)) →ₗ[F] (J → F) :=
  ⟨⟨fun x j => x.val.val (.inr j),by intros; rfl⟩,by intros; rfl⟩

theorem last_range (L : Lens F K) (M : MapV K I J) :
    LinearMap.range (L.last M) = L.detected M := by
  ext f
  constructor
  · rintro ⟨⟨⟨x,y,⟨z,rfl⟩,he⟩,hh⟩,rfl⟩
    refine ⟨z,fun i => ?_,fun j => he (.inr j)⟩
    have h0 : x (.inl i) = 0 := congrFun (show L.fst M ⟨x,_⟩ = 0 from hh) i
    simpa only [h0] using! he (.inl i)
  · rintro ⟨x,hx,h⟩
    refine ⟨⟨⟨Sum.elim 0 f,_,⟨x,rfl⟩,?_⟩,show (0:I → F) = 0 from rfl⟩,rfl⟩
    exact Sum.rec hx h

abbrev count (L : Lens F K) (M : MapV K I J) := Module.finrank F (L.detected M)

theorem rank_sum (L : Lens F K) (M : MapV K I J) :
    Module.finrank F (L.safe M) + L.count M = size I := by
  have hi : Function.Injective (L.last M) := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    cases i with
    | inl i => exact congrFun (show L.fst M x.val = L.fst M y.val from x.property.trans y.property.symm) i
    | inr j => exact congrFun h j
  rw [count,← first_range,← last_range,LinearMap.finrank_range_of_inj hi,
    LinearMap.finrank_range_add_finrank_ker,graph_rank]

end Lens

end MatrixComplexity.LimitedRandomness
