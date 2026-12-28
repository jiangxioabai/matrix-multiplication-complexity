import MatrixComplexityLean.PrecisionShapes

/-! # Adjoint-weighted coefficients for a scalar mixed block -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}

open RidgePrediction
namespace Hessian

variable {G : Graph I J n} {P : Program X n} {u : Leaf X I} {v : Leaf X J}

def Local (P : Program X n) (g : Gate X n) (u : Leaf X I) (v : Leaf X J)
    (a b : Fin n) : Prop :=
  ∀ x, let A := jets P u v x a
       let B := jets P u v x b
       let T := jets (P.push g) u v x 0
       ∃ p q d e f h : ℝ,
         (∀ i, T.left i = p*A.left i+q*B.left i) ∧
         (∀ j, T.right j = p*A.right j+q*B.right j) ∧
         ∀ i j, T.mixed i j = p*A.mixed i j+q*B.mixed i j +
           ((d*A.left i*A.right j+e*A.left i*B.right j) +
            (f*B.left i*A.right j+h*B.left i*B.right j))

def update (c : ℕ → ℝ) (s : ℕ) (p q d e f h : ℝ) (i : ℕ) :=
  if i < 6*s then c i else
    match i - 6*s with
    | 0 => p
    | 1 => q
    | 2 => d
    | 3 => e
    | 4 => f
    | _ => h

theorem preserve (c : ℕ → ℝ) (s : ℕ) (p q d e f h : ℝ) {z : Formula} (hv : z.vars ≤ 6*s) :
    z.ev (update c s p q d e f h) = z.ev c :=
  Formula.ev_ext fun i hi => if_pos (hi.trans_le hv)

theorem weighted (A : Data (Fin n)) (w : Data (Fin (n+1))) (a b : Fin n) (p q : ℝ) :
    (∑ i, (w i.succ + (if a=i then w 0*p else 0) + (if b=i then w 0*q else 0)) * A i) =
    (∑ i, w i.succ * A i) + w 0*p*A a + w 0*q*A b := by
  simp [add_mul,Finset.sum_add_distrib,ite_mul]

theorem Fits.step {g : Gate X n} (h : Fits G P u v) (hs : Small G s) {a b : Fin n}
    (hp : Local P g u v a b) : Fits (G.step s a b) (P.push g) u v := by
  intro x w
  obtain ⟨p,q,d,e,f,r,hl,hr,ho⟩ := hp x
  obtain ⟨c,hL,hR,hO⟩ := h x (fun i =>
    w i.succ + (if a=i then w 0*p else 0) + (if b=i then w 0*q else 0))
  let c' := update c s p q (w 0*d) (w 0*e) (w 0*f) (w 0*r)
  have eqL (z i) : (G.left z i).ev c' = (jets P u v x z).left i :=
    (preserve _ _ _ _ _ _ _ _ (hs.left z i).1).trans (hL z i)
  have eqR (z j) : (G.right z j).ev c' = (jets P u v x z).right j :=
    (preserve _ _ _ _ _ _ _ _ (hs.right z j).1).trans (hR z j)
  have eqH (i j) : (G.out (i,j)).ev c' = (G.out (i,j)).ev c :=
    preserve _ _ _ _ _ _ _ _ (hs.out (i,j)).1
  have h₀ : c' (6*s) = p := by simp [c',update]
  have h₁ : c' (6*s+1) = q := by simp [c',update]
  have h₂ : c' (6*s+2) = w 0*d := by simp [c',update]
  have h₃ : c' (6*s+3) = w 0*e := by simp [c',update]
  have h₄ : c' (6*s+4) = w 0*f := by simp [c',update]
  have h₅ : c' (6*s+5) = w 0*r := by simp [c',update]
  refine ⟨c',?_,?_,?_⟩
  · intro z i
    refine Fin.cases ?_ (fun k => ?_) z
    · rw [hl i]
      simp only [Graph.step,Fin.cons_zero,blend,Formula.ev,eqL,h₀,h₁]
    · exact eqL k i
  · intro z j
    refine Fin.cases ?_ (fun k => ?_) z
    · rw [hr j]
      simp only [Graph.step,Fin.cons_zero,blend,Formula.ev,eqR,h₀,h₁]
    · exact eqR k j
  · intro i j
    rw [Fin.sum_univ_succ,ho i j]
    simp only [Graph.step,term,Formula.ev,eqL,eqR,eqH,h₂,h₃,h₄,h₅,hO]
    rw [weighted (fun z => (jets P u v x z).mixed i j) w a b p q]
    simp only [jets,Program.evalJet,Program.runWith,Fin.cons_succ]
    ring

end Hessian

end MatrixComplexity.AttentionPrecision
