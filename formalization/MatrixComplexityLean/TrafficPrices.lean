import MatrixComplexityLean.TrafficSpecialize

/-! # The independent transport and spectral laws used in the communication bound -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

structure Arms where
  x : ℝ
  y : ℝ
  z : ℝ
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z

def Arms.scale (r : Arms) : ℝ := r.x+r.y+r.z-(r.x⁻¹+r.y⁻¹+r.z⁻¹)⁻¹

theorem Arms.positive (r : Arms) : 0 < r.scale := by
  have hx := r.hx
  have hy := r.hy
  have hz := r.hz
  have h : (r.x⁻¹+r.y⁻¹+r.z⁻¹)⁻¹ ≤ (r.x⁻¹)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith [inv_pos.mpr hy,inv_pos.mpr hz])
  rw [inv_inv] at h
  unfold Arms.scale
  linarith

def wireCost (r : Arms) (n : ℕ) (d : ℝ) := (n:ℝ) ^ (d/r.scale)

theorem wireCost_mono (r : Arms) {t : ℝ} (ht : 0 ≤ t) (h : n ≤ m) :
    wireCost r n t ≤ wireCost r m t :=
  Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (div_nonneg ht r.positive.le)

theorem wireCost_nonneg (r : Arms) (n : ℕ) (t : ℝ) : 0 ≤ wireCost r n t :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

abbrev Array4 (K I J X O : Type) := I → J → X → O → K

variable {P Q R S : Type} [Field K]

def plain (f : I × J × X → K) : Array4 K I J X Unit := fun i j k _ => f (i,j,k)

def product (f : Array4 K I J X O) (g : Array4 K A B C P) :
    Array4 K (I × A) (J × B) (X × C) (O × P) :=
  fun i j k o => f i.1 j.1 k.1 o.1 * g i.2 j.2 k.2 o.2

def glue (f g : Array4 K I J X Unit) : Array4 K (I⊕I) (J⊕J) (X⊕X) Unit
  | .inl i,.inl j,.inl k => f i j k
  | .inr i,.inr j,.inr k => g i j k
  | _,_,_ => 0

def transport [Fintype I] [Fintype J] [Fintype X] [Fintype O] (f : Array4 K I J X O)
    (a : I → A → K) (b : J → B → K) (c : X → C → K) (d : O → K) : Array4 K A B C Unit :=
  fun i j k _ => ∑ u, ∑ v, ∑ w, (∑ o, d o * f u v w o) * a u i * b v j * c w k

def same (K : Type) [Field K] {n : ℕ} (i j : Fin n) : K := if i=j then 1 else 0

def label (K : Type) [Field K] (n : ℕ) : Array4 K (Fin n) (Fin n) (Fin n) Unit :=
  fun i j k _ => if i=j ∧ i=k then 1 else 0

/-- Exponential of the placement price divided by the three-tip label scale.
The fourth site is the common origin. Only finite arrays enter the laws.
The zero convention extends the exponentiated price to the zero tensor. -/
structure Price (K : Type) [Field K] (r : Arms) where
  val : {I J X O : Type} → Array4 K I J X O → ℝ
  zero : ∀ {I J X : Type} [Fintype I] [Fintype J] [Fintype X],
    val (0 : Array4 K I J X Unit) = 0
  prod : ∀ {I J X O A B C P : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype O]
    [Fintype A] [Fintype B] [Fintype C] [Fintype P]
    (f : Array4 K I J X O) (g : Array4 K A B C P), val (product f g) = val f * val g
  reindex : ∀ {I J X O A B C P : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype O]
    (f : Array4 K I J X O) (a : A ≃ I) (b : B ≃ J) (c : C ≃ X) (d : P ≃ O),
    val (fun i j k l => f (a i) (b j) (c k) (d l)) = val f
  apply : ∀ {I J X O A B C : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype O]
    [Fintype A] [Fintype B] [Fintype C] (f : Array4 K I J X O)
    (a : I → A → K) (b : J → B → K) (c : X → C → K) (d : O → K),
    val (transport f a b c d) ≤ val f
  sum : ∀ {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
    (f g : Array4 K I J X Unit), val (glue f g) = val f + val g
  common : ∀ n, val (label K n) = n
  ax : ∀ n, val (fun (i : Fin n) (_ : Unit) (k : Fin n) (_ : Unit) =>
    same K i k) = wireCost r n (r.x+r.z)
  ab : ∀ n, val (fun (i j : Fin n) (_ _ : Unit) => same K i j) = wireCost r n (r.x+r.y)
  bx : ∀ n, val (fun (_ : Unit) (j k : Fin n) (_ : Unit) => same K j k) = wireCost r n (r.y+r.z)
  ao : ∀ n, val (fun (i : Fin n) (_ _ : Unit) (o : Fin n) => same K i o) = wireCost r n r.x
  bo : ∀ n, val (fun (_ : Unit) (j : Fin n) (_ : Unit) (o : Fin n) => same K j o) = wireCost r n r.y
  xo : ∀ n, val (fun (_ _ : Unit) (k o : Fin n) => same K k o) = wireCost r n r.z

/-- Projection of the independent placement theorem to any four points on
three rays, with finite subfield coefficients. No schedule or bound enters. -/
def SpectralPlacement : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (r : Arms), Nonempty (Price K r)

def foldMaps (K : Type) [Field K] [DecidableEq I] (i : I ⊕ I) (j : I) :=
  if Sum.elim id id i = j then (1:K) else 0

theorem foldMaps_eq [Fintype I] [DecidableEq I] (f : I ⊕ I → K) (i : I) :
    (∑ x, f x * foldMaps K x i) = f (.inl i) + f (.inr i) := by
  rw [Fintype.sum_sum_type]
  have hl : (∑ x, f (.inl x) * foldMaps K (.inl x) i) = f (.inl i) := by
    rw [Finset.sum_eq_single i]
    · simp [foldMaps]
    · intro b _ hb; simp [foldMaps,hb]
    · simp
  have hr : (∑ x, f (.inr x) * foldMaps K (.inr x) i) = f (.inr i) := by
    rw [Finset.sum_eq_single i]
    · simp [foldMaps]
    · intro b _ hb; simp [foldMaps,hb]
    · simp
  rw [hl,hr]

theorem Price.subadd [Fintype I] [Fintype J] [Fintype X] {r : Arms}
    [DecidableEq I] [DecidableEq J] [DecidableEq X]
    (φ : Price K r) (f g : I × J × X → K) :
    φ.val (plain (f+g)) ≤ φ.val (plain f) + φ.val (plain g) := by
  have h := φ.apply (glue (plain f) (plain g)) (foldMaps K (I:=I))
    (foldMaps K (I:=J)) (foldMaps K (I:=X)) (fun _ => 1)
  rw [φ.sum] at h
  refine le_trans (le_of_eq (congrArg φ.val ?_)) h
  funext i j k _
  simp only [transport, Fintype.sum_unique,one_mul]
  simp_rw [foldMaps_eq]
  simp_rw [Finset.sum_add_distrib,foldMaps_eq]
  simp_rw [Finset.sum_add_distrib,foldMaps_eq]
  simp [plain,glue]

end MatrixComplexity.Communication
