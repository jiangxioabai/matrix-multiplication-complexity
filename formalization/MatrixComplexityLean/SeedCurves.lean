import MatrixComplexityLean.SeedSmooth

/-! # Directional derivatives of residuals along ordinary curves -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

variable [RCLike F] {o : Alphabet F} {T : Type} [Fintype T]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace F E]

def DVec (f : F → I → F) (a : I → F) (t : F) :=
  ∀ i, HasDerivAt (fun u => f u i) (a i) t

theorem Row.curve (r : Row F X) {t : F} {f : F → X → F} {a : X → F}
    (h : ∀ i, r.wt i ≠ 0 → HasDerivAt (fun u => f u i) (a i) t) :
    HasDerivAt (fun u => r.app (RingHom.id F) (f u)) (r.lin (RingHom.id F) a) t := by
  change HasDerivAt (fun u => r.bias + ∑ i, r.wt i * f u i) (∑ i, r.wt i * a i) t
  refine HasDerivAt.const_add _
    (HasDerivAt.fun_sum (A:=fun i u => r.wt i * f u i) fun i _ => ?_)
  by_cases e : r.wt i = 0
  · simp only [e,zero_mul]; exact hasDerivAt_const _ _
  exact (h i e).const_mul _

theorem Smooth.deriv {t a b : F} {f g : F → F} {k : Op} (hs : Smooth o)
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t)
    (h : k.valid o (f t) (g t)) :
    HasDerivAt (fun u => k.act o (f u) (g u))
      (Straight.rate (f t) (g t) (k.act o (f t) (g t)) a b k) t := by
  cases k
  · exact hf.fun_mul hg
  · have hn : g t ≠ 0 := h
    have e : (a - f t / g t * b) / g t = (a * g t - f t * b) / g t ^ 2 := by
      field_simp
    rw [Straight.rate,Op.act,e]
    exact hf.div hg hn
  · exact (hs.exp' h _).comp _ hf
  · rw [Straight.rate,div_eq_inv_mul]
    exact (hs.log' h.1 _ h.2.1).comp _ hf

namespace Straight
variable {S : Straight F I T m} {t : F} {f : F → I → F} {a : I → F}

theorem valid.curve (h : S.valid (RingHom.id F) o (f t)) (hs : Smooth o) (hf : DVec f a t) :
    DVec (fun u => S.run (RingHom.id F) o (f u)) (S.forward (RingHom.id F) o (f t) a) t := by
  intro i
  induction i using S.byRow with
  | hi i => exact hf i
  | hg i hl hr =>
    rw [S.forward_out]
    have he := hs.deriv ((S.gate i).left.curve hl) ((S.gate i).right.curve hr) (h i)
    unfold update
    simp_rw [S.out]
    exact he

theorem valid.test_curve (h : S.valid (RingHom.id F) o (f t)) (hs : Smooth o)
    (hf : DVec f a t) :
    DVec (fun u => S.res (RingHom.id F) o (f u)) (S.diff (RingHom.id F) o (f t) a) t :=
  fun i => (S.test i).curve fun j _ => h.curve hs hf j

end Straight

def halfSquare (a : I → K) := dp a a / 2

theorem DVec.squared {t : F} {f : F → I → F} {a : I → F} (h : DVec f a t) :
    HasDerivAt (fun u => halfSquare (f u)) (dp (f t) a) t := by
  have he := (HasDerivAt.fun_sum (u:=Finset.univ)
    (A:=fun i u => f u i*f u i) (A':=fun i => a i*f t i + f t i*a i)
    (fun i _ => (h i).fun_mul (h i))).div_const 2
  rw [Finset.sum_add_distrib,show (∑ i, a i*f t i) = dp (f t) a from dp_comm _ _] at he
  change HasDerivAt _ ((dp (f t) a + dp (f t) a)/2) _ at he
  rw [show (dp (f t) a + dp (f t) a)/2 = dp (f t) a by ring] at he
  exact he

def Straight.pot (S : Straight F I T m) (o : Alphabet F) (x : I → F) :=
  halfSquare (S.res (RingHom.id F) o x)

theorem Straight.valid.pot_curve {S : Straight F I T m} {t : F} {f : F → I → F} {a : I → F}
    (h : S.valid (RingHom.id F) o (f t)) (hs : Smooth o) (hf : DVec f a t) :
    HasDerivAt (fun u => S.pot o (f u)) (dp (S.force (RingHom.id F) o (f t)) a) t := by
  have he := (h.test_curve hs hf).squared
  rw [S.force_eq _ _ h,Implicit.grad_spec]
  rw [Straight.diff,S.forward_eq _ _ h] at he
  exact he

end MatrixComplexity.LimitedRandomness
