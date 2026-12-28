import MatrixComplexityLean.PrecisionExpressions

/-! # Free polynomial slots for the first and second partials -/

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

def bit (b : Bool) : Formula := if b then .one else .zero
def Graph.load (G : Graph I J n) (l : I → Bool) (r : J → Bool) : Graph I J (n+1) :=
  ⟨Fin.cons (bit ∘ l) G.left,Fin.cons (bit ∘ r) G.right,G.out⟩

def blend (s : ℕ) (f g : Formula) : Formula :=
  .add (.mul (.slot (6*s)) f) (.mul (.slot (6*s+1)) g)

def term (s k : ℕ) (f g : Formula) : Formula :=
  .mul (.mul (.slot (6*s+k)) f) g

def Graph.step (G : Graph I J n) (s : ℕ) (a b : Fin n) : Graph I J (n+1) :=
  ⟨Fin.cons (fun i => blend s (G.left a i) (G.left b i)) G.left,
   Fin.cons (fun j => blend s (G.right a j) (G.right b j)) G.right,
   fun z => .add (G.out z) (.add
     (.add (term s 2 (G.left a z.1) (G.right a z.2)) (term s 3 (G.left a z.1) (G.right b z.2)))
     (.add (term s 4 (G.left b z.1) (G.right a z.2)) (term s 5 (G.left b z.1) (G.right b z.2))))⟩

theorem Small.load (h : Small G s) (l : I → Bool) (r : J → Bool) : Small (G.load l r) s := by
  refine ⟨?_,?_,h.out⟩
  · intro a i
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [Graph.load,bit]; split <;> simp [Formula.vars,Formula.wt]
    · simpa [Graph.load] using h.left j i
  · intro a i
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [Graph.load,bit]; split <;> simp [Formula.vars,Formula.wt]
    · simpa [Graph.load] using h.right j i

theorem Small.step (h : Small G s) (a b : Fin n) : Small (G.step s a b) (s+1) := by
  refine ⟨?_,?_,?_⟩
  · intro c i
    have := h.left a i
    have := h.left b i
    refine Fin.cases ?_ (fun j => ?_) c
    · simp only [Graph.step,Fin.cons_zero,blend,Formula.vars,Formula.wt]; omega
    · simp only [Graph.step,Fin.cons_succ]; have := h.left j i; omega
  · intro c i
    have := h.right a i
    have := h.right b i
    refine Fin.cases ?_ (fun j => ?_) c
    · simp only [Graph.step,Fin.cons_zero,blend,Formula.vars,Formula.wt]; omega
    · simp only [Graph.step,Fin.cons_succ]; have := h.right j i; omega
  · intro z
    have := h.left a z.1
    have := h.left b z.1
    have := h.right a z.2
    have := h.right b z.2
    have := h.out z
    simp only [Graph.step,term,Formula.vars,Formula.wt]
    omega

abbrev jets (P : Program X n) (u : Leaf X I) (v : Leaf X J) (x : Data X) :=
  P.evalJet x (dir u) (dir v)

def Plain (P : Program X n) (g : Gate X n) (u : Leaf X I) (v : Leaf X J)
    (l : I → Bool) (r : J → Bool) : Prop :=
  ∀ x, let z := jets (P.push g) u v x 0
       (∀ i, z.left i = if l i then 1 else 0) ∧ (∀ j, z.right j = if r j then 1 else 0) ∧
       ∀ i j, z.mixed i j = 0

theorem Fits.load {g : Gate X n} (h : Fits G P u v) {l : I → Bool} {r : J → Bool}
    (hp : Plain P g u v l r) : Fits (G.load l r) (P.push g) u v := by
  intro x w
  obtain ⟨c,hL,hR,hO⟩ := h x (fun a => w a.succ)
  obtain ⟨hl,hr,ho⟩ := hp x
  refine ⟨c,?_,?_,?_⟩
  · intro a i
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [hl i]
      simp [Graph.load,bit]; split <;> rfl
    · simpa [Graph.load,Program.evalJet,Program.runWith] using hL j i
  · intro a i
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [hr i]
      simp [Graph.load,bit]; split <;> rfl
    · simpa [Graph.load,Program.evalJet,Program.runWith] using hR j i
  · intro i j
    rw [Fin.sum_univ_succ,ho i j,mul_zero,zero_add]
    simpa [Graph.load,Program.evalJet,Program.runWith] using hO i j

end Hessian

end MatrixComplexity.AttentionPrecision
