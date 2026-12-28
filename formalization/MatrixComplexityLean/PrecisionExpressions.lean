import MatrixComplexityLean.PrecisionModel
import MatrixComplexityLean.RidgeDictionary

/-! # Bounded integer polynomial expressions with independent slots -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}

open RidgePrediction
namespace Hessian

inductive Formula where
  | zero
  | one
  | slot (q : ℕ)
  | add (a b : Formula)
  | mul (a b : Formula)

namespace Formula
variable [CommSemiring K]

def ev (c : ℕ → K) : Formula → K
  | .zero => 0
  | .one => 1
  | .slot i => c i
  | .add a b => ev c a + ev c b
  | .mul a b => ev c a * ev c b

def wt : Formula → ℕ
  | .add a b => max a.wt b.wt + 1
  | .mul a b => a.wt + b.wt
  | _ => 1

def vars : Formula → ℕ
  | .slot i => i+1
  | .add a b | .mul a b => max a.vars b.vars
  | _ => 0

theorem wt_pos (f : Formula) : 0 < f.wt := by
  induction f <;> simp only [wt] <;> omega

theorem ev_ext {f : Formula} {c d : ℕ → K} (h : ∀ i, i < f.vars → c i = d i) :
    f.ev c = f.ev d := by
  induction f with
  | zero | one => rfl
  | slot i => exact h i (Nat.lt_succ_self _)
  | add a b ha hb | mul a b ha hb =>
    simp only [vars] at h
    simp only [ev,ha (fun i hi => h i (by omega)),hb (fun i hi => h i (by omega))]

theorem ev_bound (f : Formula) {d : ℕ} (hd : 2 ≤ d) {c : ℕ → ℕ} (h : ∀ i, c i ≤ d) :
    f.ev c ≤ d^f.wt := by
  induction f with
  | zero => exact Nat.zero_le _
  | one => simpa [ev,wt] using show 1 ≤ d by omega
  | slot i => simpa [ev,wt] using h i
  | mul a b ha hb => rw [ev,wt,pow_add]; exact Nat.mul_le_mul ha hb
  | add a b ha hb =>
    rw [ev,wt,pow_succ]
    apply le_trans _ (Nat.mul_le_mul_left _ hd)
    rw [mul_two]
    exact Nat.add_le_add (ha.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
      (hb.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

theorem finite (p w : ℕ) : {f : Formula | f.vars ≤ p ∧ f.wt ≤ w}.Finite := by
  induction w with
  | zero => exact Set.finite_empty.subset fun f h => False.elim ((not_le.mpr (wt_pos f)) h.2)
  | succ w ih =>
    let T := ih.prod ih
    apply (((((finite_singleton Formula.zero).union (finite_singleton Formula.one)).union
      ((Set.finite_Iio p).image Formula.slot)).union
        (T.image (fun q => add q.1 q.2))).union (T.image (fun q => mul q.1 q.2))).subset
    rintro f ⟨hv,hw⟩
    cases f with
    | zero | one => simp
    | slot i =>
      exact Or.inl (Or.inl (Or.inr ⟨i,by simpa [vars] using hv,rfl⟩))
    | add a b =>
      simp only [vars,wt] at hv hw
      exact Or.inl (Or.inr ⟨(a,b),⟨⟨by dsimp; omega,by dsimp; omega⟩,
        ⟨by dsimp; omega,by dsimp; omega⟩⟩,rfl⟩)
    | mul a b =>
      have := wt_pos a
      have := wt_pos b
      simp only [vars,wt] at hv hw
      exact Or.inr ⟨(a,b),⟨⟨by dsimp; omega,by dsimp; omega⟩,
        ⟨by dsimp; omega,by dsimp; omega⟩⟩,rfl⟩

end Formula

abbrev Leaf (X I : Type) := X → I → Bool
def dir (v : Leaf X I) (x : X) (i : I) : ℝ := if v x i then 1 else 0
abbrev Grid (I J : Type) := I × J → Formula

structure Graph (I J : Type) (n : ℕ) where
  left : Fin n → I → Formula
  right : Fin n → J → Formula
  out : Grid I J

structure Small (G : Graph I J n) (s : ℕ) : Prop where
  left : ∀ a i, (G.left a i).vars ≤ 6*s ∧ (G.left a i).wt ≤ 2*s+1
  right : ∀ a j, (G.right a j).vars ≤ 6*s ∧ (G.right a j).wt ≤ 2*s+1
  out : ∀ z, (G.out z).vars ≤ 6*s ∧ (G.out z).wt ≤ 8*s+1

def Fits (G : Graph I J n) (P : Program X n) (u : Leaf X I) (v : Leaf X J) : Prop :=
  ∀ (x : Data X) (w : Data (Fin n)), ∃ c : ℕ → ℝ,
    (∀ a i, (G.left a i).ev c = (P.evalJet x (dir u) (dir v) a).left i) ∧
    (∀ a j, (G.right a j).ev c = (P.evalJet x (dir u) (dir v) a).right j) ∧
    ∀ i j, (G.out (i,j)).ev c = ∑ a, w a * (P.evalJet x (dir u) (dir v) a).mixed i j

end Hessian

end MatrixComplexity.AttentionPrecision
