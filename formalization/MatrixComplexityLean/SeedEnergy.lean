import MatrixComplexityLean.SeedHessianRank

/-! # Scaled potential derivatives on moving input graphs -/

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

abbrev Tracks (I Z : Type) := I⊕Z

structure Energy (K X : Type) [Field K] [Fintype X] where
  g : X → K
  H : MapV K X X
  T : Tri K (X → K) (X → K) (X → K)
  symm : ∀ x y, dp (H x) y = dp (H y) x

def Energy.form (E : Energy K X) (a b : X → K) := dp (E.H a) b

structure Varies (E : Energy K X) (δ : Motion K) (v : X → K) : Prop where
  grad : δ.vec E.g = E.H v
  hess : ∀ a b, δ (E.form a b) = E.T v a b + E.form (δ.vec a) b + E.form a (δ.vec b)

variable {T : Type} [Fintype T]
def Implicit.energy (S : Implicit K I X J T) (res : T → K) (t : K) : Energy K I where
  g := t⁻¹ • S.grad res
  H := t⁻¹ • S.hess res
  T a b c := t⁻¹ * S.third res a b c
  symm a b := by simp only [LinearMap.smul_apply,dp_scale,S.hess_swap res a b]

theorem Implicit.Along.varies {S : Implicit K I X J T} {δ : Motion K} {v : I → K}
    {t : K} {res : T → K} (h : S.Along δ v res) (ht : t ≠ 0) (he : δ t = 0) :
    Varies (S.energy res t) δ v := by
  have h0 : δ t⁻¹ = 0 := by simpa using δ.quot 1 ht he
  constructor
  · change δ.vec (t⁻¹ • S.grad res) = t⁻¹ • S.hess res v
    rw [← h.grad]
    ext
    simp [Motion.mul,h0]
  · intro a b
    change δ (dp (t⁻¹ • S.hess res a) b) = t⁻¹*S.third res v a b +
      dp (t⁻¹ • S.hess res (δ.vec a)) b + dp (t⁻¹ • S.hess res a) (δ.vec b)
    rw [dp_scale,dp_scale,dp_scale,δ.mul,h0,h.hess]
    ring

theorem Implicit.energy_terms [CharZero K] (S : Implicit K I X J T) (res : T → K) (t : K) :
    Terms (S.energy res t).T (4*size J) := (S.third_rank res).scale _

theorem Implicit.energy_bound (S : Implicit K I X J T) (res : T → K) (t : K)
    (h : linearSize S.R ≤ size J) : linearSize (S.energy res t).H ≤ 3*size J := by
  apply le_trans _ (S.hess_bound res h)
  apply size_ker
  intro x hx
  change t⁻¹ • S.hess res x = 0
  rw [hx,smul_zero]

variable {Z : Type} [Fintype Z]
def zz (I : Type) (K Z : Type) [Field K] : MapV K Z (I⊕Z) := merge 0 LinearMap.id
def base (P : MapV K I Z) : MapV K I (I⊕Z) := merge LinearMap.id P

def vertical (E : Energy K (I⊕Z)) : MapV K Z Z := (adj (zz I K Z)).comp (E.H.comp (zz I K Z))
def cross (E : Energy K (I⊕Z)) (P : MapV K I Z) : MapV K Z I :=
  (adj (base P)).comp (E.H.comp (zz I K Z))

theorem vert_pair (E : Energy K (I⊕Z)) (x y : Z → K) :
    E.form (zz I K Z x) (zz I K Z y) = dp (vertical E x) y := by
  rw [Energy.form,dp_comm,adj_spec,dp_comm]; rfl

theorem cross_pair (E : Energy K (I⊕Z)) (P : MapV K I Z) (x : Z → K) (y : I → K) :
    E.form (zz I K Z x) (base P y) = dp (cross E P x) y := by
  rw [Energy.form,dp_comm,adj_spec,dp_comm]; rfl

theorem merged_bound (E : Energy K (I⊕Z)) (P : MapV K I Z) :
    linearSize (merge (vertical E) (cross E P)) ≤ linearSize E.H := by
  apply le_trans _ (size_comp E.H (zz I K Z))
  apply size_ker
  intro x hx
  change E.H (zz _ _ _ x) = 0 at hx
  funext i; cases i <;> simp [merge,vertical,cross,hx]

theorem zz_vec (δ : Motion K) (x : Z → K) : δ.vec (zz I K Z x) = zz I K Z (δ.vec x) := by
  change δ.vec (Sum.elim (0 : I → K) x) = Sum.elim (0 : I → K) (δ.vec x)
  rw [Motion.vec_elim,Motion.vec_zero]

end MatrixComplexity.LimitedRandomness
