import MatrixComplexityLean.TrafficBook

/-! # Tensor sums with bounded local dimensions -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {S S' : Set (Data I)} {R R' : Set (Data J)} {W W' : Set (Data K)}
  {F G : Data (I × J × K)}

def simple (x : Data I) (y : Data J) (z : Data K) : Data (I × J × K) :=
  fun i => x i.1 * y i.2.1 * z i.2.2

def box (S : Set (Data I)) (R : Set (Data J)) (W : Set (Data K)) :=
  Submodule.span ℝ {f | ∃ x ∈ S, ∃ y ∈ R, ∃ z ∈ W, f = simple x y z}

theorem in_box {x : Data I} {y : Data J} {z : Data K} (hx : x ∈ S) (hy : y ∈ R) (hz : z ∈ W) :
    simple x y z ∈ box S R W := Submodule.subset_span ⟨_,hx,_,hy,_,hz,rfl⟩

def Narrow (a b c : ℕ) (F : Data (I × J × K)) :=
  ∃ S R W, Small S a ∧ Small R b ∧ Small W c ∧ F ∈ box S R W

inductive Cover (a b c : ℕ) : Data (I × J × K) → ℕ → Prop
  | zero : Cover a b c 0 0
  | one {F : Data (I × J × K)} (h : Narrow a b c F) : Cover a b c F 1
  | add {F G : Data (I × J × K)} {s t : ℕ} (h : Cover a b c F s) (g : Cover a b c G t) : Cover a b c (F+G) (s+t)

theorem Small.enum {A : Set X} (h : Small A a) :
    ∃ (l : ℕ) (v : Fin l → X), l ≤ a ∧ Set.range v = A := by
  obtain ⟨T,ht,hc⟩ := h
  let F := T.filter (· ∈ A)
  let e := F.equivFin
  refine ⟨_,fun i => (e.symm i).val,(Finset.card_filter_le _ _).trans hc,?_⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact (Finset.mem_filter.mp (e.symm i).property).2
  · intro hx
    let j : F := ⟨x,Finset.mem_filter.mpr ⟨ht hx,hx⟩⟩
    exact ⟨e j,by simp [j]⟩

theorem box_range (x : A → Data I) (y : B → Data J) (z : C → Data K) :
    box (range x) (range y) (range z) =
    Submodule.span ℝ (range fun d : A × B × C => simple (x d.1) (y d.2.1) (z d.2.2)) := by
  unfold box
  congr 1
  ext f
  constructor
  · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,_,⟨k,rfl⟩,rfl⟩
    exact ⟨(i,j,k),rfl⟩
  · rintro ⟨⟨i,j,k⟩,rfl⟩
    exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,_,⟨k,rfl⟩,rfl⟩

variable {c : ℕ}

theorem Narrow.core (h : Narrow a b c F) :
    ∃ (i j k : ℕ) (x : Fin i → Data I) (y : Fin j → Data J) (z : Fin k → Data K)
      (d : Fin i × Fin j × Fin k → ℝ), i ≤ a ∧ j ≤ b ∧ k ≤ c ∧
      ∀ e, F e = ∑ l, d l*x l.1 e.1*y l.2.1 e.2.1*z l.2.2 e.2.2 := by
  obtain ⟨S,R,W,hS,hR,hW,h⟩ := h
  obtain ⟨i,x,hx,rfl⟩ := hS.enum
  obtain ⟨j,y,hy,rfl⟩ := hR.enum
  obtain ⟨k,z,hz,rfl⟩ := hW.enum
  rw [box_range] at h
  obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h
  refine ⟨_,_,_,x,y,z,d,hx,hy,hz,fun e => ?_⟩
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,simple,mul_assoc] using!
    (congrFun hd e).symm

theorem Small.product {S : Set X} {R : Set Y} (hx : Small S a) (hy : Small R b) : Small (S ×ˢ R) (a*b) := by
  obtain ⟨F,hF,h⟩ := hx
  obtain ⟨G,hG,h'⟩ := hy
  exact ⟨F ×ˢ G,fun _ h => Finset.mem_product.mpr ⟨hF h.1,hG h.2⟩,
    (Finset.card_product _ _).le.trans (Nat.mul_le_mul h h')⟩

theorem Small.square {S : Set (Data Y → ℝ)} (hx : Small S a) :
    ∃ R : Set (Data Y → ℝ), Small R (a*a) ∧
      Submodule.span ℝ R = Submodule.span ℝ S * Submodule.span ℝ S := by
  let R := (fun p : (Data Y → ℝ) × (Data Y → ℝ) => p.1*p.2) '' (S ×ˢ S)
  refine ⟨R,(hx.product hx).image _,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨f,g⟩,⟨hf,hg⟩,rfl⟩
    exact Submodule.mul_mem_mul (Submodule.subset_span hf) (Submodule.subset_span hg)
  · rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact ⟨(x,y),⟨hx,hy⟩,rfl⟩

end MatrixComplexity.Communication
