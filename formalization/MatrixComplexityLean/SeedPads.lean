import MatrixComplexityLean.SeedVariation

/-! # Zero extension and adjoints of coordinate restrictions -/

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

def pad (e : A ↪ I) (v : A → K) (i : I) := ∑ a, if e a = i then v a else 0

@[simp] theorem pad_e (e : A ↪ I) (v : A → K) (i : A) : pad e v (e i) = v i := by
  simp [pad]

theorem pad_zero {e : A ↪ I} {i : I} (h : ∀ a, e a ≠ i) (v : A → K) : pad e v i = 0 := by
  simp [pad,h]

theorem adj_drop (M : MapV K I J) (e : A ↪ J) (x : A → K) :
    adj M (pad e x) = adj (dropTo M e) x := by
  funext i
  change dp (M (basisV K i)) (pad e x) = dp (fun j => M (basisV K i) (e j)) x
  simp only [dp,pad,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp

theorem pad_dir (e : A ↪ I) (x : A → K) (δ : Motion K) :
    δ.vec (pad e x) = pad e (δ.vec x) := by
  funext i
  by_cases hi : ∃ a, e a = i
  · obtain ⟨a,rfl⟩ := hi
    simp
  · push Not at hi
    simp [pad_zero hi]

variable [RCLike F] {L : Lens F K}

theorem TameVec.pad {x : A → K} (h : TameVec L x) (e : A ↪ I) :
    TameVec L (LimitedRandomness.pad e x) := by
  intro i
  by_cases hi : ∃ a, e a = i
  · obtain ⟨a,rfl⟩ := hi
    simpa using h a
  · push Not at hi
    rw [pad_zero hi]
    exact L.small_zero.limited

theorem lens_vec (L : Lens F K) (x : A → F) : TameVec L (L.vec x) :=
  fun i => (L.near_lift _).limited

omit [Fintype A] [Fintype B] [Fintype C]
theorem Terms.swap {T : Tri K A B C} (h : Terms T r) :
    Terms (fun b a c => T a b c) r := by
  obtain ⟨a,b,c,he⟩ := h
  exact ⟨b,a,c,fun i j k => (he _ _ _).trans
    (Finset.sum_congr rfl fun _ _ => by ring)⟩

theorem Terms.rotate {T : Tri K A B C} (h : Terms T r) :
    Terms (fun b c a => T a b c) r := by
  obtain ⟨a,b,c,he⟩ := h
  exact ⟨b,c,a,fun i j k => (he _ _ _).trans
    (Finset.sum_congr rfl fun _ _ => by ring)⟩

theorem Terms.minus {T : Tri K A B C} (h : Terms T r) :
    Terms (fun a b c => -T a b c) r := by simpa using h.scale (-1)

end MatrixComplexity.LimitedRandomness
