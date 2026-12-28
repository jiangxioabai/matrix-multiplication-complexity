import MatrixComplexityLean.SeedSimultaneous

/-! # Realizing integer polynomial arcs by frozen germs -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Arcs
open Asymptotics
variable [Fintype I] [Fintype J]

variable {y : I → J → ℝ} {e : ℝ → J → ℝ} {f : (J → ℝ) → ℝ}

open Lens
variable {K : Type} [Field K] {L : Lens ℝ K} {x τ : K}

theorem read_pow (L : Lens ℝ K) (x : K) (n : ℕ) :
    ∀ᶠ t in puncture, L.read t (x^n) = (L.read t x)^n := by
  induction n with
  | zero => simpa using L.const 1
  | succ n ih =>
    filter_upwards [ih,L.mul (x^n) x] with t ht he
    simp only [pow_succ,he,ht]

theorem frozen_pow (D : Motion K) (hx : D x = 0) (n : ℕ) : D (x^n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ,D.mul,hx,ih]

theorem frozen_nat (D : Motion K) (n : ℕ) : D (n:K) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

theorem Built.realize (h : Built y e) (D : A → Motion K)
    (hy : ∀ i j l, D i (L.lift (y j l))=0)
    (τ : K) (hτ : ∀ i, D i τ=0) :
    ∃ v : J → K, (∀ i, (D i).vec v=0) ∧
      ∀ᶠ t in puncture, down L t v = e (L.read t τ) := by
  induction h generalizing τ with
  | zero => exact ⟨0,fun _ => Motion.vec_zero _,down_zero L J⟩
  | @shift e h j a b c ha hb ih =>
    obtain ⟨v,hv,he⟩ := ih (τ^b) (fun i => frozen_pow _ (hτ i) _)
    let r := (c:K)*τ^a
    refine ⟨v + r • up L (y j),?_,?_⟩
    · intro i
      rw [Motion.vec_add,hv,zero_add]
      ext l
      simp [r,up,Motion.mul,frozen_nat,frozen_pow _ (hτ i),hy]
    have hc : ∀ᶠ t in puncture, L.read t (c:K) = (c:ℝ) := by simpa using L.const (c:ℝ)
    filter_upwards [he,down_add L v (r • up L (y j)),read_pow L τ b,
      read_pow L τ a,L.mul c (τ^a),hc,down_up L (y j),
      eventually_all.mpr fun i => L.mul r (up L (y j) i)] with t he ha hb hp hm hc hd hu
    rw [ha,he,hb]
    congr 1
    ext i
    change L.read t (r * up L (y j) i) = (c:ℝ)*(L.read t τ)^_ * y j i
    rw [hu i,show L.read t (up L (y j) i)=y j i from congrFun hd i]
    unfold r
    rw [hm,hc,hp]

end Arcs

end MatrixComplexity.LimitedRandomness
